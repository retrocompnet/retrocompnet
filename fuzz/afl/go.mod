module retrocomp.network/fuzz/afl

go 1.27

require (
	google.golang.org/protobuf v1.36.12
	retrocomp.network/librcn-api v0.0.0
	retrocomp.network/pkg/keytable v0.0.0
)

replace (
	retrocomp.network/librcn-api => ./.staging/librcn-api
	retrocomp.network/pkg/keytable => ./.staging/keytable
)
