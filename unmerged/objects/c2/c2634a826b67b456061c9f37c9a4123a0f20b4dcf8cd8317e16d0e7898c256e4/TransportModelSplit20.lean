import Q484.CrystalFull.TransportFreeClosed19
import Q484.CrystalFull.TransportModelSmall20
import Q484.Crystal.TraceTransportGraphBase

namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential TrivSqZeroExt
universe u
set_option maxHeartbeats 3000000
variable {R A B M : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [AddCommGroup M] [Module R M] [Module A M]
    [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    {I : Ideal A} {N : ℕ} {L : Type*}

theorem modelSplit20 (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    [Algebra W.CoordinateRing B] [IsScalarTower R W.CoordinateRing B]
    [IsLocalization.Away (AdjoinRoot.root W.polynomial) B]
    (h : DividedPowers I) (δ : Derivation R A M)
    (Q : TracePathAtlas R (TrivSqZeroExt A M) B (splitIdeal I M) N L)
    (pos : 0 < N) (hs : (N : TrivSqZeroExt A M) = 0)
    (i j : L) (f : B →ₐ[R] A)
    (hi : Q.f i = (traceGraphAlg (0 : Derivation R A M)).comp f)
    (hj : Q.f j = (traceGraphAlg δ).comp f) (x y : B) :
    (Q.integral (splitPD h M) pos hs i j (x • D R B y)).snd = f x • δ (f y) := by
  let K := RingHom.ker (fstHom A A M).toRingHom
  have sub : K ≤ splitIdeal I M := by
    intro z hz
    change z.fst = 0 at hz
    change z.fst ∈ I
    rw [hz]
    exact I.zero_mem
  have high (z : TrivSqZeroExt A M) (hz : z ∈ K) (n : ℕ) (hn : 2 ≤ n) :
      (splitPD h M).dpow n z = 0 := by
    change z.fst = 0 at hz
    have eq : z = inr z.snd := TrivSqZeroExt.ext hz rfl
    rw [eq]
    exact splitPD_high h z.snd n hn
  have diff (z : B) : Q.f j z - Q.f i z ∈ K := by
    change (Q.f j z - Q.f i z).fst = 0
    rw [hj,hi,fst_sub]
    exact sub_self (f z)
  rw [Q.integral_small_ideal20 W (splitPD h M) pos hs i j K sub high diff x y,
    hi,hj]
  change f x • (δ (f y) - (0 : M)) + MulOpposite.op (f y - f y) • (0 : M) = _
  rw [sub_zero,smul_zero,add_zero]

#print axioms modelSplit20

theorem modelSplitForm20 (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    [Algebra W.CoordinateRing B] [IsScalarTower R W.CoordinateRing B]
    [IsLocalization.Away (AdjoinRoot.root W.polynomial) B]
    (h : DividedPowers I) (δ : Derivation R A M)
    (Q : TracePathAtlas R (TrivSqZeroExt A M) B (splitIdeal I M) N L)
    (pos : 0 < N) (hs : (N : TrivSqZeroExt A M) = 0)
    (i j : L) (f : B →ₐ[R] A)
    (hi : Q.f i = (traceGraphAlg (0 : Derivation R A M)).comp f)
    (hj : Q.f j = (traceGraphAlg δ).comp f) (ω : Ω[B⁄R]) :
    (Q.integral (splitPD h M) pos hs i j ω).snd =
      δ.liftKaehlerDifferential (freeFormPull f ω) := by
  let π : TrivSqZeroExt A M →ₗ[R] M :=
    { toFun := fun z => z.snd
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine kahler_add_ext (π.comp (Q.integral (splitPD h M) pos hs i j))
    ((δ.liftKaehlerDifferential.restrictScalars R).comp (freeFormPull f)) ?_ ω
  intro x y
  change (Q.integral (splitPD h M) pos hs i j (x • D R B y)).snd =
    δ.liftKaehlerDifferential (freeFormPull f (x • D R B y))
  rw [modelSplit20 W h δ Q pos hs i j f hi hj,freeFormPull_pair,map_smul,
    Derivation.liftKaehlerDifferential_comp_D]

#print axioms modelSplitForm20
end Q484.CrystalFull
