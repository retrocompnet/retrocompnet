//go:build linux

package main

import (
	"fmt"
	"net"
	"syscall"
	"time"
)

// tcpUserTimeoutOpt is Linux's TCP_USER_TIMEOUT socket option (0x12),
// matching google.golang.org/grpc/internal/syscall/syscall_linux.go without
// adding external dependencies.
const tcpUserTimeoutOpt = 0x12

// setTCPUserTimeout configures TCP_USER_TIMEOUT on TCP connections so
// unacknowledged writes fail promptly even when wrapped in *trackedConn
// (which hides *net.TCPConn from gRPC's own TCP_USER_TIMEOUT setup).
func setTCPUserTimeout(conn net.Conn, d time.Duration) error {
	if d <= 0 {
		return nil
	}
	tcpConn, ok := conn.(*net.TCPConn)
	if !ok {
		return nil
	}
	rawConn, err := tcpConn.SyscallConn()
	if err != nil {
		return err
	}
	ms := int(d / time.Millisecond)
	var sockErr error
	if ctrlErr := rawConn.Control(func(fd uintptr) {
		sockErr = syscall.SetsockoptInt(int(fd), syscall.IPPROTO_TCP, tcpUserTimeoutOpt, ms)
	}); ctrlErr != nil {
		return ctrlErr
	}
	return sockErr
}

func getTCPUserTimeout(conn net.Conn) (time.Duration, error) {
	if tc, ok := conn.(*trackedConn); ok {
		conn = tc.Conn
	}
	tcpConn, ok := conn.(*net.TCPConn)
	if !ok {
		return 0, fmt.Errorf("connection %T is not *net.TCPConn", conn)
	}
	rawConn, err := tcpConn.SyscallConn()
	if err != nil {
		return 0, err
	}
	var ms int
	var sockErr error
	if ctrlErr := rawConn.Control(func(fd uintptr) {
		ms, sockErr = syscall.GetsockoptInt(int(fd), syscall.IPPROTO_TCP, tcpUserTimeoutOpt)
	}); ctrlErr != nil {
		return 0, ctrlErr
	}
	if sockErr != nil {
		return 0, sockErr
	}
	return time.Duration(ms) * time.Millisecond, nil
}
