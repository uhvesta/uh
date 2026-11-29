const std = @import("std");

pub const RingError = error{
    BufferFull,
    BufferEmpty,
};

pub fn RingBuffer(comptime T: type, comptime capacity: usize) type {
    return struct {
        const Self = @This();

        storage: [capacity]T = undefined,
        head: usize = 0,
        tail: usize = 0,
        count: usize = 0,

        pub fn init() Self {
            return Self{};
        }

        pub fn len(self: *const Self) usize {
            return self.count;
        }

        pub fn isEmpty(self: *const Self) bool {
            return self.count == 0;
        }

        pub fn isFull(self: *const Self) bool {
            return self.count == capacity;
        }

        pub fn push(self: *Self, value: T) RingError!void {
            if (self.count == capacity) {
                return RingError.BufferFull;
            }
            self.storage[self.tail] = value;
            self.tail = (self.tail + 1) % capacity;
            self.count += 1;
        }

        pub fn pop(self: *Self) RingError!T {
            if (self.count == 0) {
                return RingError.BufferEmpty;
            }
            const item = self.storage[self.head];
            self.head = (self.head + 1) % capacity;
            self.count -= 1;
            return item;
        }

        pub fn peek(self: *const Self) ?T {
            if (self.count == 0) {
                return null;
            }
            return self.storage[self.head];
        }

        pub fn clear(self: *Self) void {
            self.head = 0;
            self.tail = 0;
            self.count = 0;
        }
    };
}

test "ring buffer push and pop" {
    var ring = RingBuffer(i64, 4).init();
    try std.testing.expect(ring.isEmpty());

    try ring.push(101);
    try ring.push(202);
    try std.testing.expectEqual(@as(usize, 2), ring.len());
    try std.testing.expectEqual(@as(?i64, 101), ring.peek());

    const first = try ring.pop();
    const second = try ring.pop();
    try std.testing.expectEqual(@as(i64, 101), first);
    try std.testing.expectEqual(@as(i64, 202), second);
    try std.testing.expect(ring.isEmpty());
}
