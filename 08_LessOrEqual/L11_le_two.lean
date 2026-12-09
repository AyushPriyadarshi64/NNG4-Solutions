namespace MyNat

theorem le_two (x : ℕ) (hx : x ≤ 2) : x = 0 ∨ x = 1 ∨ x = 2 := by
  cases x with y
  left
  rfl
  rw [two_eq_succ_one] at hx ⊢
  apply succ_le_succ at hx
  apply le_one at hx
  cases hx with h1 h2
  right
  left
  rw[h1]
  rw[one_eq_succ_zero]
  rfl
  right
  right
  rw[h2]
  rfl

end MyNat
