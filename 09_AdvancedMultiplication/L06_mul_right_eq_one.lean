namespace MyNat

theorem mul_right_eq_one (x y : ℕ) (h : x * y = 1) : x = 1 := by
  have h1 : x * y ≠ 0
  rw[h]
  symm
  apply zero_ne_one
  apply le_mul_right at h1
  rw[h] at h1
  apply le_one at h1
  cases h1  with h2 h3
  rw[h2,zero_mul] at h
  tauto
  exact h3

end MyNat
