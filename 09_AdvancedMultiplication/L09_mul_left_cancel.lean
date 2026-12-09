namespace MyNat

theorem mul_left_cancel (a b c : ℕ) (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  contrapose! ha
  have h0 : b≤c ∨ c≤b
  apply le_total
  cases h0 with h1 h2
  cases h1 with d hd
  cases d with n hn
  rw[add_zero] at hd
  tauto
  rw[hd] at h
  rw[mul_add] at h
  symm at h
  apply add_right_eq_self at h
  rw[mul_succ] at h
  apply add_left_eq_zero at h
  exact h
  cases h2 with e he
  cases e with m hm
  rw[add_zero] at he
  tauto
  rw[he] at h
  rw[mul_add] at h
  apply add_right_eq_self at h
  rw[mul_succ] at h
  apply add_left_eq_zero at h
  exact h

end MyNat
