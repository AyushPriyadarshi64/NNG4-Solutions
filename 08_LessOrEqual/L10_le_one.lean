namespace MyNat

theorem le_one (x : ℕ) (hx : x ≤ 1) : x = 0 ∨ x = 1 := by
  induction x with d hd
  left
  rfl
  right
  cases hx with n hn
  rw[succ_add,one_eq_succ_zero] at hn
  apply succ_inj at hn
  symm at hn
  apply add_right_eq_zero at hn
  rw[hn]
  rw[one_eq_succ_zero]
  rfl

end MyNat
