namespace MyNat

theorem add_left_eq_zero (a b : ℕ) : a + b = 0 → b = 0 := by
  rw[add_comm]
  apply add_right_eq_zero

end MyNat
