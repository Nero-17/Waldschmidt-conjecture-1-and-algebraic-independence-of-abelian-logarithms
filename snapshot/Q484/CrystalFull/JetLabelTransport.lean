import Q484.CrystalFull.JetLabelAux
import Q484.CrystalFull.JetSectionModel
import Q484.CrystalFull.JetSectionLabel

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height IsLocalRing WeierstrassCurve.Affine

set_option maxHeartbeats 2400000 in
theorem jetLabelTransport {A R F K : Type} [CommRing A] [IsLocalRing A] [CommRing R]
    [Field F] [Field K] [DecidableEq (ResidueField A)] [DecidableEq F] [DecidableEq K]
    (D : WeierstrassCurve (ResidueField A))
    (W : WeierstrassCurve A) (ι : A →+* F) (inj : Function.Injective ι)
    (φ : A →+* R) (i : R →+* K) (π : R →+* ResidueField A)
    (comm : ∀ a, π (φ a) = residue A a)
    (E : WeierstrassCurve F) (V : WeierstrassCurve K) [V.IsElliptic]
    (source : E = W.map ι) (target : V = W.map (i.comp φ))
    (r₀ : E.toAffine.Point →+ D.toAffine.Point) (hr₀ : TracePointResidue ι (residue A) E D r₀)
    (r : V.toAffine.Point →+ D.toAffine.Point) (hr : TracePointResidue i π V D r)
    (N : ℕ) (hn : 0 < N) (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (lift : ∀ T : D.toAffine.Point, N • T = 0 → ∃ P, r₀ P = T)
    (P : E.toAffine.Point) (hp : r₀ P ≠ 0) :
    ∃ Q : V.toAffine.Point, r Q = r₀ P ∧ (N • P = 0 → N • Q = 0) := by
  subst E V
  obtain ⟨a,b,ha,hb,rx,ry⟩ := jetSection_coords ι (residue A) _ D r₀ hr₀ P hp
  obtain ⟨q,coords,_⟩ := jetSection_transport W ι inj (i.comp φ) D r₀ hr₀
  obtain ⟨h,_⟩ := coords P hp a b ha hb
  refine ⟨Point.some _ _ h,?_,?_⟩
  · obtain ⟨hd,he⟩ := hr.integral (φ a) (φ b) h
    refine he.trans ?_
    generalize r₀ P = T at hp rx ry ⊢
    cases T with
    | zero => exact (hp rfl).elim
    | some x y hxy =>
      rw [Point.some.injEq]
      exact ⟨(comm a).trans rx,(comm b).trans ry⟩
  · intro ht
    obtain ⟨_,hs⟩ := jetSection_specialize W ι inj (i.comp φ) D r₀ hr₀ N hn card lift
      a b P ht hp ha hb
    exact hs

end Q484.CrystalFull
