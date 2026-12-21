import Q484.CrystalFull.TransportArrowPair20

namespace Q484.Crystal

/-- Read the two squares separately in a fixed reference frame.  Injectivity
is needed only for the frame, even over a nonreduced coefficient ring. -/
theorem transport_basis_same26 {S E : Type*} [CommRing S]
    (frame : S × S → E) (faithful : Function.Injective frame)
    (U V P Q : (S × S) →ₗ[S] (S × S))
    (X Y : Matrix (Fin 2) (Fin 2) S) (w₀ w₁ : E)
    (left : ∀ v w, (v = (1,0) ∧ w = w₀) ∨ (v = (0,1) ∧ w = w₁) →
      ∃ q, frame q = w ∧
        ((U v).1 * X 0 0 + (U v).2 * X 1 0,
         (U v).1 * X 0 1 + (U v).2 * X 1 1) = P q)
    (right : ∀ v w, (v = (1,0) ∧ w = w₀) ∨ (v = (0,1) ∧ w = w₁) →
      ∃ q, frame q = w ∧
        ((V v).1 * Y 0 0 + (V v).2 * Y 1 0,
         (V v).1 * Y 0 1 + (V v).2 * Y 1 1) = Q q) :
    ∃! M : Matrix (Fin 2) (Fin 2) S,
      frame (M 0 0,M 0 1) = w₀ ∧ frame (M 1 0,M 1 1) = w₁ ∧
      traceTransportRowMatrix U * X = M * traceTransportRowMatrix P ∧
      traceTransportRowMatrix V * Y = M * traceTransportRowMatrix Q := by
  obtain ⟨a,ha,ua⟩ := left (1,0) w₀ (.inl ⟨rfl,rfl⟩)
  obtain ⟨b,hb,ub⟩ := left (0,1) w₁ (.inr ⟨rfl,rfl⟩)
  obtain ⟨c,hc,vc⟩ := right (1,0) w₀ (.inl ⟨rfl,rfl⟩)
  obtain ⟨d,hd,vd⟩ := right (0,1) w₁ (.inr ⟨rfl,rfl⟩)
  rw [faithful (hc.trans ha.symm)] at vc
  rw [faithful (hd.trans hb.symm)] at vd
  refine ⟨!![a.1,a.2; b.1,b.2], ⟨ha,hb,
    transport_arrow_pair_rows20 U P X a b ua ub,
    transport_arrow_pair_rows20 V Q Y a b vc vd⟩, ?_⟩
  intro N h
  have e := faithful (h.1.trans ha.symm)
  have f := faithful (h.2.1.trans hb.symm)
  ext i j
  fin_cases i <;> fin_cases j
  · exact congrArg Prod.fst e
  · exact congrArg Prod.snd e
  · exact congrArg Prod.fst f
  · exact congrArg Prod.snd f

#print axioms transport_basis_same26
end Q484.Crystal
