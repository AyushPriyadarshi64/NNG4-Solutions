namespace MyNat

example : succ (succ 0) + succ (succ 0) ≠ succ (succ (succ (succ (succ 0)))) := by
  intro h
  rw[add_succ] at h
  apply succ_inj at h
  rw[add_succ] at h
  apply succ_inj at h
  rw[add_zero] at h
  apply succ_inj at h
  apply succ_inj at h
  apply zero_ne_succ at h
  exact h

end MyNat
