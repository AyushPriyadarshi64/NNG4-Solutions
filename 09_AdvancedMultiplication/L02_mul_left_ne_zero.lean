namespace MyNat

theorem mul_left_ne_zero (a b : ℕ) (h : a * b ≠ 0) : b ≠ 0 := by
  contrapose! h
  rw[h,mul_zero]
  rfl

end MyNat
