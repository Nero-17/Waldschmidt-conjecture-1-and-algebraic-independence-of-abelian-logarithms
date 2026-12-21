import Q484.CrystalFull.TransportUnramifiedPick

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing
variable {K : Type} [NormedField K] [IsUltrametricDist K]
local notation "Ball" => traceTransportBall K

theorem transportSecondReference {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] Ball]
    {S : Subalgebra ℤ_[p] Ball} [IsAdicComplete (Ideal.span {(p:S)}) S]
    {k : Subfield (ResidueField Ball)} (δ : S →+* k)
    (sur : Function.Surjective δ) (ker : RingHom.ker δ = Ideal.span {(p:S)})
    (red : ∀ z, k.subtype (δ z) = residue Ball z.val)
    (hf : ∀ x, ‖((traceTransportBall K).subtype.comp S.val.toRingHom) x‖ ≤ 1)
    (E : WeierstrassCurve k) [E.IsElliptic] :
    let f := (traceTransportBall K).subtype.comp S.val.toRingHom
    ∃ J : WeierstrassCurve S, J.IsElliptic ∧ J.map δ = E ∧
      J.map ((residue Ball).comp (f.codRestrict Ball hf)) = E.map k.subtype := by
  letI := transport_pick_local δ sur (by rw [ker]; exact IsAdicComplete.le_jacobson _)
  obtain ⟨a,ha⟩ := sur E.a₁
  obtain ⟨b,hb⟩ := sur E.a₂
  obtain ⟨c,hc⟩ := sur E.a₃
  obtain ⟨d,hd⟩ := sur E.a₄
  obtain ⟨e,he⟩ := sur E.a₆
  let J : WeierstrassCurve S := ⟨a,b,c,d,e⟩
  have hJ : J.map δ = E := WeierstrassCurve.ext_iff.mpr ⟨ha,hb,hc,hd,he⟩
  refine ⟨J,(transport_vertical_universal δ E J hJ).1,hJ,?_⟩
  rw [← hJ]
  ext1 <;> exact (red _).symm

#print axioms transportSecondReference
end Q484.CrystalFull
