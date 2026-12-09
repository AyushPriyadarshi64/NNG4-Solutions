namespace MyNat

example (x : ℕ) (h : x + 1 = 4) : x = 3 := by
  rw[four_eq_succ_three] at h
  rw[one_eq_succ_zero] at h
  rw[add_succ] at h
  rw[add_zero] at h
  apply succ_inj at h
  exact h

end MyNat
