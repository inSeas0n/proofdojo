ifeq ($(origin CC),default)
CC := clang-18
endif
CFLAGS := -std=c11 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-omit-frame-pointer
TARGET := /tmp/pcek_sandbox

.PHONY: all test clean

all: $(TARGET)

$(TARGET): pcek_sandbox.c
	$(CC) $(CFLAGS) -o $(TARGET) pcek_sandbox.c

test: $(TARGET)
	ASAN_OPTIONS=detect_leaks=0:abort_on_error=1:halt_on_error=1 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 $(TARGET) --self-test
	ASAN_OPTIONS=detect_leaks=0:abort_on_error=1:halt_on_error=1 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 $(TARGET) --eval-vectors

clean:
	rm -f $(TARGET) pcek_sandbox
