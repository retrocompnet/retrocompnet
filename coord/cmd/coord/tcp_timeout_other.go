//go:build !linux

package main

import (
	"errors"
	"net"
	"time"
)

func setTCPUserTimeout(net.Conn, time.Duration) error {
	return nil
}

func getTCPUserTimeout(net.Conn) (time.Duration, error) {
	return 0, errors.New("TCP_USER_TIMEOUT is only supported on Linux")
}
