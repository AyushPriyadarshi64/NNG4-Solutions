namespace MyNat

theorem one_ne_zero : (1 : ℕ) ≠ 0 := by
  intro h1
  symm at h1
  apply zero_ne_one at h1
  exact h1

end MyNat
