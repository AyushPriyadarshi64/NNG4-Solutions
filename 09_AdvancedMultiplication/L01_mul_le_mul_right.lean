namespace MyNat

theorem mul_le_mul_right (a b t : ℕ) (h : a ≤ b) : a * t ≤ b * t := by
  cases h with c hc
  use (c*t)
  rw[hc]
  rw[add_mul]
  rfl

end MyNat
