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
        dropped_count: usize = 0,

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

        // Reordered above `push` to demonstrate same-file move detection in Zig.
        pub fn pop(self: *Self) RingError!T {
            if (self.count == 0) {
                return RingError.BufferEmpty;
            }
            const item = self.storage[self.head];
            self.head = (self.head + 1) % capacity;
            self.count -= 1;
            return item;
        }

        pub fn push(self: *Self, value: T) RingError!void {
            if (self.count == capacity) {
                self.dropped_count += 1;
                return RingError.BufferFull;
            }
            self.storage[self.tail] = value;
            self.tail = (self.tail + 1) % capacity;
            self.count += 1;
        }

        pub fn pushOverwrite(self: *Self, value: T) void {
            if (self.count == capacity) {
                self.head = (self.head + 1) % capacity;
                self.count -= 1;
                self.dropped_count += 1;
            }
            self.storage[self.tail] = value;
            self.tail = (self.tail + 1) % capacity;
            self.count += 1;
        }

        pub fn drainInto(self: *Self, dest: []T) usize {
            var written: usize = 0;
            while (written < dest.len and self.count > 0) : (written += 1) {
                dest[written] = self.storage[self.head];
                self.head = (self.head + 1) % capacity;
                self.count -= 1;
            }
            return written;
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
            self.dropped_count = 0;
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

test "ring buffer overwrite and drain" {
    var ring = RingBuffer(i64, 3).init();
    ring.pushOverwrite(10);
    ring.pushOverwrite(20);
    ring.pushOverwrite(30);
    ring.pushOverwrite(40);
    try std.testing.expectEqual(@as(usize, 1), ring.dropped_count);

    var out: [3]i64 = undefined;
    const n = ring.drainInto(&out);
    try std.testing.expectEqual(@as(usize, 3), n);
    try std.testing.expectEqual(@as(i64, 20), out[0]);
    try std.testing.expectEqual(@as(i64, 40), out[2]);
}
