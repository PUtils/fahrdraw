//! The binding against the library, on the shared vectors (tests/make_vectors.py, written to build/vectors.txt by `make`): every
//! answer and every word the reference's. FAHRDRAW_VECTORS names another file.
//!
//!     zig test src/test.zig -I../../include -L../../build -lfahrdraw -lc -rpath ../../build
//!
//! On macOS 26 add -target aarch64-macos.15.0: Zig 0.15's linker cannot read that SDK's libSystem. `make test-bindings` does both.
const std = @import("std");
const fd = @import("fahrdraw.zig");

fn numbers(allocator: std.mem.Allocator, field: []const u8) ![]u64 {
    var out: std.ArrayList(u64) = .empty;
    var it = std.mem.tokenizeAny(u8, field, " \t\r");
    while (it.next()) |t| try out.append(allocator, std.fmt.parseInt(u64, t, 10) catch continue);
    return out.toOwnedSlice(allocator);
}

fn counted(f: []const u64) []const u64 {
    return f[1 .. 1 + f[0]];
}

fn sameWords(a: []const u32, b: []const u64) bool {
    if (a.len != b.len) return false;
    for (a, b) |x, y| if (x != y) return false;
    return true;
}

/// A signed number, written as its 32-bit two's complement.
fn s32(v: u64) i32 {
    return @bitCast(@as(u32, @intCast(v)));
}

fn codeOf(r: fd.Error!void) u64 {
    r catch |e| return fd.code(e);
    return 0;
}

test "the vectors" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try fd.init(64 << 20);
    const path = std.process.getEnvVarOwned(a, "FAHRDRAW_VECTORS") catch try a.dupe(u8, "../../build/vectors.txt");
    const text = try std.fs.cwd().readFileAlloc(a, path, 1 << 26);
    var tests: usize = 0;
    var bad: usize = 0;
    var lines = std.mem.splitScalar(u8, text, '\n');
    while (lines.next()) |line| {
        if (line.len == 0) continue;
        var fs: std.ArrayList([]u64) = .empty;
        var parts = std.mem.splitScalar(u8, line, '|');
        while (parts.next()) |p| try fs.append(a, try numbers(a, p));
        const f = fs.items;
        var good = true;
        switch (line[0]) {
            'K' => good = sameWords(fd.kernel(), counted(f[1])),
            'T' => good = sameWords(fd.kernelTiled(), counted(f[1])),
            'A' => good = sameWords(fd.angleTable(@intCast(f[1][0])) orelse &.{}, counted(f[2])),
            'B' => {
                const m: usize = @intCast(f[1][3]);
                const b = try fd.Buffer.begin(@intCast(f[1][0]), @intCast(f[1][1]), @intCast(f[1][2]));
                for (f[2 .. 2 + m]) |x| {
                    const u = struct {
                        fn at(v: []const u64, k: usize) u32 {
                            return @intCast(v[k]);
                        }
                    }.at;
                    try switch (x[0]) {
                        1 => b.clear(u(x, 1)),
                        2 => b.rect(u(x, 1), u(x, 2), u(x, 3), u(x, 4), u(x, 5)),
                        3 => b.tri(u(x, 1), u(x, 2), u(x, 3), u(x, 4), u(x, 5), u(x, 6), u(x, 7)),
                        5 => b.image(u(x, 1), u(x, 2), u(x, 3), u(x, 4), u(x, 5), u(x, 6), u(x, 7), u(x, 8), u(x, 9), u(x, 10), u(x, 11), u(x, 12), u(x, 13), u(x, 14)),
                        6 => b.glyph(u(x, 1), u(x, 2), u(x, 3), u(x, 4), u(x, 5), u(x, 6), u(x, 7), u(x, 8), u(x, 9)),
                        7 => b.paint(u(x, 1), u(x, 2), u(x, 3), u(x, 4), u(x, 5), u(x, 6), u(x, 7), u(x, 8), u(x, 9)),
                        8 => b.clip(u(x, 1), u(x, 2), u(x, 3), u(x, 4)),
                        9 => b.cover(u(x, 1), u(x, 2), u(x, 3), u(x, 4), u(x, 5), u(x, 6), u(x, 7)),
                        10 => b.shape(u(x, 1)),
                        else => b.blend(u(x, 1)),
                    };
                }
                const want = counted(f[4 + m]);
                if (b.bins(a, @intCast(f[2 + m][0]))) |got| {
                    good = f[3 + m][0] == 0 and sameWords(got.words, want) and got.longest == want[3];
                } else |e| switch (e) {
                    error.OutOfMemory => return e,
                    else => |fe| good = f[3 + m][0] == fd.code(fe) and want.len == 0,
                }
            },
            'X' => {
                const s = f[2];
                const g = f[3];
                const k = f[4];
                const glyphs = try a.alloc(fd.Glyph, @intCast(g[0]));
                for (glyphs, 0..) |*x, i| {
                    const e = g[1 + 8 * i ..][0..8];
                    x.* = .{ .codepoint = @intCast(e[0]), .gx = @intCast(e[1]), .gy = @intCast(e[2]), .gw = @intCast(e[3]), .gh = @intCast(e[4]), .bx = s32(e[5]), .by = s32(e[6]), .advance = s32(e[7]) };
                }
                const kerns = try a.alloc(fd.Kern, @intCast(k[0]));
                for (kerns, 0..) |*x, i| x.* = .{ .left = @intCast(k[1 + 3 * i]), .right = @intCast(k[2 + 3 * i]), .adjust = s32(k[3 + 3 * i]) };
                const font = fd.Font.init(@intCast(s[0]), @intCast(s[1]), s32(s[2]), glyphs, kerns);
                const bs = counted(f[5]);
                const bytes = try a.alloc(u8, bs.len);
                for (bytes, bs) |*x, y| x.* = @intCast(y);
                const b = try fd.Buffer.begin(@intCast(f[1][0]), @intCast(f[1][1]), @intCast(f[1][2]));
                const pre: usize = @intCast(f[1][3]);
                for (0..pre) |_| try b.clear(0);
                var r: u64 = 0;
                var pen: fd.Pen = .{ .x = 0, .y = 0 };
                if (b.text(font, bytes, s32(s[3]), s32(s[4]), @intCast(s[5]))) |p| {
                    pen = p;
                } else |e| {
                    r = fd.code(e);
                }
                good = r == f[6][0] and pen.x == s32(f[6][1]) and pen.y == s32(f[6][2]) and sameWords(try b.words(a), counted(f[7]));
            },
            'C' => {
                const w = try a.alloc(u32, f[2][0]);
                for (w, counted(f[2])) |*x, y| x.* = @intCast(y);
                if (fd.check(w, @intCast(f[1][0]))) |i| {
                    good = f[3].len == 4 and f[3][0] == 0 and f[3][1] == i.width and f[3][2] == i.height and f[3][3] == i.commands;
                } else |e| {
                    good = f[3].len == 1 and f[3][0] == fd.code(e);
                }
            },
            else => {
                const m: usize = @intCast(f[1][3]);
                var have: std.ArrayList(u64) = .empty;
                var words: []const u32 = &.{};
                if (fd.Buffer.begin(@intCast(f[1][0]), @intCast(f[1][1]), @intCast(f[1][2]))) |b| {
                    try have.append(a, 0);
                    for (f[2 .. 2 + m]) |x| {
                        const u = struct {
                            fn at(v: []const u64, k: usize) u32 {
                                return @intCast(v[k]);
                            }
                        }.at;
                        try have.append(a, codeOf(switch (x[0]) {
                            1 => b.clear(u(x, 1)),
                            2 => b.rect(u(x, 1), u(x, 2), u(x, 3), u(x, 4), u(x, 5)),
                            3 => b.tri(u(x, 1), u(x, 2), u(x, 3), u(x, 4), u(x, 5), u(x, 6), u(x, 7)),
                            5 => b.image(u(x, 1), u(x, 2), u(x, 3), u(x, 4), u(x, 5), u(x, 6), u(x, 7), u(x, 8), u(x, 9), u(x, 10), u(x, 11), u(x, 12), u(x, 13), u(x, 14)),
                            6 => b.glyph(u(x, 1), u(x, 2), u(x, 3), u(x, 4), u(x, 5), u(x, 6), u(x, 7), u(x, 8), u(x, 9)),
                            7 => b.paint(u(x, 1), u(x, 2), u(x, 3), u(x, 4), u(x, 5), u(x, 6), u(x, 7), u(x, 8), u(x, 9)),
                            8 => b.clip(u(x, 1), u(x, 2), u(x, 3), u(x, 4)),
                            9 => b.cover(u(x, 1), u(x, 2), u(x, 3), u(x, 4), u(x, 5), u(x, 6), u(x, 7)),
                            10 => b.shape(u(x, 1)),
                            else => b.blend(u(x, 1)),
                        }));
                    }
                    words = try b.words(a);
                } else |e| try have.append(a, fd.code(e));
                good = std.mem.eql(u64, have.items, f[2 + m]) and sameWords(words, counted(f[3 + m]));
            },
        }
        tests += 1;
        if (!good) {
            bad += 1;
            if (bad <= 5) std.debug.print("WRONG: {s}\n", .{line[0..@min(line.len, 160)]});
        }
    }
    std.debug.print("{d} vectors through the Zig binding, {d} wrong\n", .{ tests, bad });
    try std.testing.expectEqual(@as(usize, 0), bad);
    try std.testing.expectError(error.Size, fd.Buffer.begin(0, 1, 100));
    try std.testing.expectError(error.State, fd.init(1 << 20));
}
