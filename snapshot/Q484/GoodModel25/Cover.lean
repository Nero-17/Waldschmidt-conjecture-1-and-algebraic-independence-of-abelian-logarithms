import Q484.Crystal.TraceTransportCanonical

namespace Q484.Crystal.GoodModel25
universe u
variable {R : Type u} [CommRing R] [Nontrivial R] {p n r : ℕ}
  {g : DividedPowers (Ideal.span {(p : R)})}
  {A B C E : WeierstrassCurve.Affine R}
  [A.IsElliptic] [B.IsElliptic] [C.IsElliptic] [E.IsElliptic]

set_option maxHeartbeats 7000000 in
theorem powerLiftSquare (hp : p.Prime) (hn : (p : R)^n = 0)
    (P : TraceFrobAction g (p^n) A B 1) (Q : TraceFrobAction g (p^n) C E 1)
    (f : TraceFrobAction g (p^n) A C (p^r)) (h : TraceFrobAction g (p^n) B E (p^r))
    (hc : ∀ a : WeierstrassCurve.Affine R → R,
      a = (fun W => W.a₁) ∨ a = (fun W => W.a₂) ∨ a = (fun W => W.a₃) ∨
      a = (fun W => W.a₄) ∨ a = (fun W => W.a₆) →
      a C - a A ^ (p^r) ∈ Ideal.span {(p : R)} ∧ a E - a C ∈ Ideal.span {(p : R)}) :
    (f.cover.homologyMap f.start f.stop).comp (Q.cover.homologyMap Q.start Q.stop) =
      (P.cover.homologyMap P.start P.stop).comp (h.cover.homologyMap h.start h.stop) := by
  have combine {x y z : R} (t : y - x ∈ Ideal.span {(p : R)} ∧
      z - y ∈ Ideal.span {(p : R)}) : z - x ∈ Ideal.span {(p : R)} := by
    rw [← sub_add_sub_cancel z y x]
    exact add_mem t.2 t.1
  obtain ⟨d⟩ := trace_transport_action_exists A E hp hn g r
    (combine (hc _ (Or.inl rfl))) (combine (hc _ (Or.inr (Or.inl rfl))))
    (combine (hc _ (Or.inr (Or.inr (Or.inl rfl)))))
    (combine (hc _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    (combine (hc _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  have first := TraceFrobAction.comp (p := p) (r := r) (s := 0) Q f d
  have second := TraceFrobAction.comp (p := p) (r := 0) (s := r) h P
  rw [zero_add] at second
  exact first.symm.trans (second d)

end Q484.Crystal.GoodModel25
