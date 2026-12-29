ifeq ($(origin CC),default)
CC := clang
endif
CFLAGS := -std=c11 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined
TARGET := /tmp/pcek_sandbox

.PHONY: all test clean

all: $(TARGET)

$(TARGET): pcek_sandbox.c
	$(CC) $(CFLAGS) -o $(TARGET) pcek_sandbox.c

test: $(TARGET)
	ASAN_OPTIONS=detect_leaks=0 $(TARGET) --self-test
	ASAN_OPTIONS=detect_leaks=0 $(TARGET) --eval-vectors

clean:
	rm -f $(TARGET) pcek_sandbox
