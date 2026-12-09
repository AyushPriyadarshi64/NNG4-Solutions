namespace MyNat

theorem mul_eq_zero (a b : ℕ) (h : a * b = 0) : a = 0 ∨ b = 0 := by
  contrapose! h
  cases h with ha hb
  apply mul_ne_zero
  exact ha
  exact hb

end MyNat
