import std/[syncio, assertions, heapqueue]

proc main =
  var h = initHeapQueue[int]()
  let items = [5, 1, 8, 3, 2, 7, 4, 6]
  for i in 0 ..< items.len:
    h.push(items[i])
  assert h.len == 8
  assert h[0] == 1

  var output: seq[int] = @[]
  while h.len > 0:
    output.add h.pop()
  assert output == @[1, 2, 3, 4, 5, 6, 7, 8]
  assert h.len == 0

  var h2 = toHeapQueue([3, 1, 2])
  assert h2.pop() == 1
  assert h2.pop() == 2
  assert h2.pop() == 3
  assert h2.len == 0

  h.push(42)
  h.push(7)
  assert h.len == 2
  h.clear()
  assert h.len == 0

  # find / contains / items
  var h3 = toHeapQueue([9, 5, 8])
  assert h3.find(5) >= 0
  assert h3.find(777) == -1
  assert 8 in h3
  assert 777 notin h3
  var isum = 0
  for x in h3.items: isum += x
  assert isum == 22

  # del removes any element and keeps the invariant
  var h4 = toHeapQueue([9, 5, 8, 1, 7])
  h4.del(0)              # remove the current root (min == 1)
  assert h4.len == 4
  var prev = -1
  while h4.len > 0:
    let v = h4.pop()
    assert v >= prev     # still drains in ascending order
    prev = v

  # empty-heap del is a safe no-op
  h4.del(0)
  h4.del(999)
  h4.del(-1)
  assert h4.len == 0

  # single-element del(0) and out-of-bounds del on single-element heap
  var hSingle = toHeapQueue([42])
  hSingle.del(-1)
  hSingle.del(1)
  hSingle.del(999)
  assert hSingle.len == 1
  assert hSingle[0] == 42
  let natZero: Natural = 0
  hSingle.del(natZero)
  assert hSingle.len == 0

  # out-of-range del(999) / del(len) / del(-1) / del(find(absent)) leave heap intact
  var hBounds = toHeapQueue([10, 20, 30])
  hBounds.del(999)
  hBounds.del(hBounds.len)
  hBounds.del(-1)
  hBounds.del(hBounds.find(777))
  assert hBounds.len == 3
  assert hBounds.pop() == 10
  assert hBounds.pop() == 20
  assert hBounds.pop() == 30

  # del(mid) (both siftUp and siftDown paths) and del(last)
  var hMid = initHeapQueue[int]()
  for x in [1, 10, 2, 20, 30, 3, 4]:
    hMid.push(x)
  let idx20 = hMid.find(20)
  assert idx20 > 0 and idx20 < hMid.len - 1
  hMid.del(idx20)        # swaps in 4 under parent 10 -> siftUp
  let idx2 = hMid.find(2)
  assert idx2 > 0 and idx2 < hMid.len - 1
  hMid.del(idx2)         # swaps in larger leaf -> siftDown
  hMid.del(hMid.len - 1) # del(last)
  assert hMid.len == 4
  var drained: seq[int] = @[]
  while hMid.len > 0:
    drained.add hMid.pop()
  for k in 1 ..< drained.len:
    assert drained[k - 1] <= drained[k]

  # replace / pushpop
  var h5 = toHeapQueue([5, 12])
  assert h5.replace(6) == 5
  assert h5[0] == 6
  assert h5.pushpop(4) == 4    # 4 <= min, returned unchanged
  assert h5.pushpop(20) == 6   # 20 > min, pops 6 and inserts 20

main()
