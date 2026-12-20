import Q484.CrystalFull.JetModelDivisionBound
namespace Q484.CrystalFull
open Q484.Crystal Q484.Height IsLocalRing WeierstrassCurve.Affine
set_option maxHeartbeats 1000000

theorem jetModelBoundAdd {A F k : Type} [CommRing A] [Field F] [Field k]
    [DecidableEq F] [DecidableEq k]
    (W : WeierstrassCurve A) (i : A →+* F) (π : A →+* k) [IsLocalHom π]
    (E : WeierstrassCurve F) (D : WeierstrassCurve k)
    (source : E = W.map i) (special : D = W.map π)
    (r : E.toAffine.Point → D.toAffine.Point) (hr : TracePointResidue i π E D r)
    {N : ℕ} (hn : 0 < N) (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (bound : Finite (killedBy N E.toAffine.Point) ∧ Nat.card (killedBy N E.toAffine.Point) ≤ N^2)
    (lift : ∀ t : D.toAffine.Point, N • t = 0 → ∃ p, N • p = 0 ∧ r p = t) :
    Nat.card {P : E.toAffine.Point // N • P = 0} = N^2 ∧ JetLabelAdd N r := by
  subst E D
  refine jetModelLiftAdd hn card bound r hr.origin lift ?_
  intro p q hp hq ne ng
  exact trace_residue_add_of_ne i π W r hr p q hp hq
    (trace_slope_coordinate _ _ _ hp hq ne ng)

theorem jetModelBoundSpecial {A R F K : Type} [CommRing A] [IsLocalRing A] [CommRing R]
    [Field F] [Field K] [DecidableEq (ResidueField A)] [DecidableEq F] [DecidableEq K]
    (D : WeierstrassCurve (ResidueField A))
    (W : WeierstrassCurve A) (ι : A →+* F) (inj : Function.Injective ι)
    (φ : A →+* R) (i : R →+* K) (π : R →+* ResidueField A) [IsLocalHom π]
    (comm : ∀ a, π (φ a) = residue A a)
    (E : WeierstrassCurve F) (V : WeierstrassCurve K) [V.IsElliptic]
    (source : E = W.map ι) (target : V = W.map (i.comp φ)) (special : D = W.map (residue A))
    (r₀ : E.toAffine.Point → D.toAffine.Point) (hr₀ : TracePointResidue ι (residue A) E D r₀)
    (r : V.toAffine.Point → D.toAffine.Point) (hr : TracePointResidue i π V D r)
    {N : ℕ} (hn : 0 < N) (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (bound : Finite (killedBy N V.toAffine.Point) ∧ Nat.card (killedBy N V.toAffine.Point) ≤ N^2) (add : JetLabelAdd N r₀)
    (lift : ∀ t : D.toAffine.Point, N • t = 0 → ∃ p, N • p = 0 ∧ r₀ p = t) :
    JetLabelAdd N r := by
  have v : V = (W.map φ).map i := by rw [target,WeierstrassCurve.map_map]
  have d : D = (W.map φ).map π := by
    rw [special,WeierstrassCurve.map_map,show π.comp φ = residue A from RingHom.ext comm]
  refine (jetModelBoundAdd (W.map φ) i π V D v d r hr hn card bound ?_).2
  intro t ht
  by_cases nt : t = 0
  · exact ⟨0,smul_zero _,hr.origin.trans nt.symm⟩
  obtain ⟨P,hP,rfl⟩ := lift t ht
  obtain ⟨a,b,ha,hb,rx,ry⟩ := jetSection_coords ι (residue A) E D r₀ hr₀ P nt
  obtain ⟨h,ht'⟩ := jetLabelFiniteTransport D W ι inj φ i π E V source target r₀ hr₀ N hn
    card add lift a b P hP nt ha hb
  obtain ⟨hd,he⟩ := hr.integral (φ a) (φ b) h
  refine ⟨_,ht',he.trans ?_⟩
  generalize r₀ P = T at nt rx ry ⊢
  cases T with
  | zero => exact (nt rfl).elim
  | some x y hxy =>
    rw [Point.some.injEq]
    exact ⟨(comm a).trans rx,(comm b).trans ry⟩
end Q484.CrystalFull


