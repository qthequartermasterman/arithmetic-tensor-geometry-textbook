namespace ReviewFixture

theorem add_zero (n : Nat) : n + 0 = n :=
  Nat.add_zero n

theorem addition_a : 2 + 0 = (2 : Nat) :=
  add_zero 2

end ReviewFixture
