namespace MyNat

theorem mul_add (a b c : ℕ) : a * (b + c) = a * b + a * c := by
  induction a with d hd
  repeat rw[zero_mul]
  rw[add_zero]
  rfl
  repeat rw[succ_mul]
  rw[hd]
  rw[add_assoc,add_assoc]
  nth_rewrite 2 [add_comm]
  nth_rewrite 6 [add_comm]
  rw[add_assoc]
  rfl

end MyNat
