namespace MyNat

theorem add_comm (a b : ℕ) : a + b = b + a := by
  induction a with d hd
  rw[add_zero]
  rw[zero_add]
  rfl
  rw[add_succ]
  rw[succ_add]
  rw[hd]
  rfl

end MyNat
