namespace MyNat

theorem add_right_eq_zero (a b : ℕ) : a + b = 0 → a = 0 := by
  cases b with d
  intro h
  rw[add_zero] at h
  exact h
  intro h1
  rw[add_succ] at h1
  apply succ_ne_zero at h1
  cases h1

end MyNat
