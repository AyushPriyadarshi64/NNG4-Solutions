namespace MyNat

theorem le_zero (x : ℕ) (hx : x ≤ 0) : x = 0 := by
  cases hx with n hn
  cases n with d
  rw[add_zero] at hn
  rw[hn]
  rfl
  rw[add_succ] at hn
  apply zero_ne_succ at hn
  cases hn

end MyNat
