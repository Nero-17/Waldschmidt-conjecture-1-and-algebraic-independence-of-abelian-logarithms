import Q484.CrystalFull.TransportCrystalPullback
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
set_option maxHeartbeats 5500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
section
variable {R B C T U V S : Type} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [CommRing U] [CommRing V] [CommRing S] [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra R U] [Algebra R V] [Algebra R S]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  [Algebra U S] [Algebra V S] [IsScalarTower R U S] [IsScalarTower R V S]
  {L M J : Type*}
  (P : PrimitiveCover R B C T U V S L M J) (i : L) (j : M)

theorem crystalOverlapSign (x : Ω[B⁄R]) (y : Ω[C⁄R]) (f : T) :
    -(P.oneMap i j ((x,y),-f)).2 =
      P.both.f (P.l i) f + P.both.integral (P.l i) (P.r j) (KaehlerDifferential.map R R C T y) := by
  change -(P.both.f (P.l i) (-f) - _) = _
  rw [map_neg,neg_sub]
  abel

theorem crystalCechBoundary (source : TraceCechBasis R B C T)
    (target : TraceCechBasis R U V S) (v w : R × R) :
    P.homologyMap i j (source.equiv v) = target.equiv w ↔
    ∃ b : U × V, P.oneMap i j (source.vector v).val - (target.vector w).val =
        kahlerTotalD R U V S b := by
  let A := cechBoundaries (kahlerTotalD R B C T) _ (kahlerTotalSquare R B C T)
  let D₀ := cechBoundaries (kahlerTotalD R U V S) _ (kahlerTotalSquare R U V S)
  let e := curveCechForms R B C T
  let d := curveCechForms R U V S
  change d.symm (P.classes i j (e (e.symm (A.mkQ (source.vector v))))) =
    d.symm (D₀.mkQ (target.vector w)) ↔ _
  rw [e.apply_symm_apply,d.symm.injective.eq_iff]
  change Submodule.Quotient.mk (p:=D₀) (P.cycles i j (source.vector v)) =
      Submodule.Quotient.mk (p:=D₀) (target.vector w) ↔ _
  rw [Submodule.Quotient.eq]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,congrArg Subtype.val hb.symm⟩
  · rintro ⟨b,hb⟩
    exact ⟨b,Subtype.ext hb.symm⟩
end

section
variable {R : Type} [CommRing R] {p e : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [IsAdicComplete (Ideal.span {(p:R)}) R]
  {A W : WeierstrassCurve R} [A.IsElliptic] [W.IsElliptic]
local notation "J" => Ideal.span {(p:R)}
theorem crystalFrobFinite (h : TraceFrobRelated p e A W) (hv : ¬ IsUnit (p:R)) (n : ℕ) :
    let q := Ideal.Quotient.mk (J^(n+1))
    ∃ P : TraceFrobAction (traceTransportPadicPD p (R ⧸ J^(n+1))) (p^(n+1))
        (A.map q) (W.map q) (p^e),
      ∀ i j v, ∃ b, P.cover.oneMap i j ((traceTransportBasis (W.map q)).vector v).val -
        ((traceTransportBasis (A.map q)).vector
          (v.1 * q (h.matrix hv 0 0) + v.2 * q (h.matrix hv 1 0),
           v.1 * q (h.matrix hv 0 1) + v.2 * q (h.matrix hv 1 1))).val =
          kahlerTotalD _ _ _ _ b := by
  intro q
  obtain ⟨P⟩ := trace_transport_matrix_reduction A W hv e h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 n
  refine ⟨P,?_⟩
  intro i j v
  apply (crystalCechBoundary P.cover i j _ _ _ _).mp
  rw [P.cover.homology_independent P.start P.stop i j]
  exact (crystalFrobPullback_iff h hv _).mpr rfl n _ P v
end
#print axioms crystalOverlapSign
#print axioms crystalCechBoundary
#print axioms crystalFrobFinite
end Q484.CrystalFull
