import Q484.HeightFull.PrescribedCurve
import Q484.HeightFull.SigmaLineCoeff
open Q484.HeightGrid
open NumberField IsLocalRing
open CategoryTheory.Limits
open Filter Q484.Criterion
open scoped Classical
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Height.IntegralTorus Q484.Main Q484.Signed Q484.Scales Q484.Division IntermediateField
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits cartierFact
variable {I K L : Type} [LinearOrder I] [Fintype I]
  [Field K] [NumberField K] [DecidableEq K] [Field L] [CharZero L] [Algebra K L] 
   [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  (W : WeierstrassCurve.Affine K) [W.IsElliptic]
  (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
  (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
  (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
noncomputable def prescribed_analytic_scale
    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ (Point (W.baseChange L)))
    (hb₀ : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) y, identify (g • y) = g • identify y)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (n : ℤ) (nonzero : n ≠ 0)
    (P : I → W.Point)
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    (sections : ∀ j, ∀ y : B.left, ∃ U : B.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ (S j).left, s ≫ (f j).left = U.ι)
    (kernel₁ : ∀ j, IsPullback (incl j) (lineBase _) (f j) 1)
    (mul : ∀ j (a b : Additive Lˣ), unitPoint K L Unit (fun _ => a+b) ≫ incl j =
      (unitPoint K L Unit (fun _ => a) ≫ incl j) * (unitPoint K L Unit (fun _ => b) ≫ incl j))
    (proj : ((fun k => identify (mapFieldPoints (arrow ≫ Pi.π (fun _ : I => B) k)
      (restrictPoints G (fieldPointArrow K L) R)))) =
      fun j => weierstrassBasePoint W L (P j))
    (q₀ : Nat.Primes → ℕ → I → Point (W.baseChange L))
    (start₀ : ∀ l i, l.val • q₀ l 0 i = weierstrassBasePoint W L (P i))
    (step₀ : ∀ l m i, l.val • q₀ l (m+1) i = q₀ l m i)
    (index₀ : 0 < (adelicKummerMap W L P q₀ start₀ step₀).range.index)

    (quasi : ℤ × ℤ →+ ℂ)
    (sigma : ℂ → ℂ) (hs : SigmaPeriods sigma Λ quasi)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (A X Y ζ : ℂ → ℂ) (d : SlopeDisc sigma A X Y ζ ⊤)
    (aff : ∀ t, sigma t ≠ 0 → ∃ he, exp t = Point.some (X t) (Y t/2) he)
    (zeroes : ∀ z, sigma z = 0 ↔ exp z = 0)
    (log : Point (W.baseChange L) → ℂ)
    (law : ∀ a, exp (log a) = complexPointEmbedding W L a)
    (r : ∀ j, fieldRows (S j) L → Additive Lˣ)
    (unit : ∀ j m, r j (Additive.ofMul (unitPoint K L Unit (fun _ => m) ≫ incl j)) = m)
    (compat : ∀ (l : Nat.Primes) (g : weierstrassKernel W L l.val) j y,
      r j (g • y) = g • r j y)

    (lift : ∀ j, fieldRows (S j) L → ℂ → ℂ → ℂ → Prop)
    (lifts : ∀ j y, ∃ z t w, lift j y z t w)
    (add : ∀ j y z t w y' z' t' w', lift j y z t w → lift j y' z' t' w' →
      lift j (y+y') (z+z') (t+t') (w+w'))
    (point : ∀ j y z t w, lift j y z t w →
      exp z = complexPointEmbedding W L (identify (mapFieldPoints (f j) y)))
    (chart : ∀ j y z t w, lift j y z t w →
      algebraMap L ℂ ((r j y).toMul : L) *
        sigmaInverse sigma z (log (weierstrassBasePoint W L (P j.val.2))) =
        Complex.exp (w - t * log (weierstrassBasePoint W L (P j.val.2))))
    (oriented : Λ (1,0) * quasi (0,1) - Λ (0,1) * quasi (1,0) =
      2 * Real.pi * Complex.I) 
    (r₀ : ℕ) (w : Col I (PairIndex I) → ℂ)
    (hw₀ : w .scalar ≠ 0) {b : ℕ} (hb : 0 < b) {j : ℕ → ℕ}
    (stop : ∀ᶠ t in atTop, let d := Fintype.card (MarkWord I (PairIndex I) (2*r₀))
      markStopped r₀ d w (cutoff b t) (level b d t) (j t))
    [Algebra.IsAlgebraic K L] [IsGalois K L]
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType B.hom]
    (ground : IntermediateField K L) [FiniteDimensional K ground]
    [GrpObj (∏ᶜ fun _ : I => B)] [∀ s, IsMonHom (Pi.π (fun _ : I => B) s)]
    (X₀ : Over (Spec (.of (𝓞 K)))) [LocallyOfFiniteType X₀.hom]
    (g : G.left ⟶ X₀.left)
    (hg : g ≫ X₀.hom = G.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))
    (c : schemeTorus K (PairIndex I) ⟶ G)
    (kernel : c ≫ arrow = lineBase _ ≫ 1)
    (hc : ∀ j, c ≫ v ≫ Pi.π S j = torusProjection K (PairIndex I) j ≫ incl j)
    (T : Finset ℕ)
    (models : ∀ l : ℕ, l.Prime → l ∉ T → ∀ N : ℕ, ¬ l ∣ N →
      ∀ (H : IntermediateField K L) (O : Type) [CommRing O] [IsDomain O]
        [IsDiscreteValuationRing O] [HenselianLocalRing O]
        [IsAlgClosed (ResidueField O)] [CharP (ResidueField O) l]
        [Algebra O H] [IsFractionRing O H] (base : 𝓞 K →+* O),
        (∀ x : 𝓞 K, algebraMap O H (base x) = algebraMap K H (x : K)) →
        LineModel G B X₀ g (fun s => arrow ≫ Pi.π (fun _ : I => B) s) c N H base) 
    {k₁ width : ℕ} (hk : 2 ≤ k₁) (hw : 0 < width)
    {C₀ E₀ T₀ E₁ : ℝ} (hC₀ : 1 ≤ C₀)
    (hT₀ : C₀+1 < T₀) (hE₀ : C₀ ≤ E₀) (hE₁ : 2 ≤ E₁)
    (size : ℕ) (p : ℕ) (hp : p.Prime) (a : ℝ) (haPos : 0 < a)
    (ha₀ : 1 / (b : ℝ) ≤ a) :=


  prescribed_curve_scale W exp Λ hexp hinj exactness G B f arrow v sq identify hb₀ R n nonzero P
    incl sections kernel₁ mul proj q₀ start₀ step₀ index₀ quasi sigma hs h₁ h₂ h₃ A X Y ζ d
    aff zeroes log law r unit compat
    (fun j => SigmaExtension.lineChart hs log (weierstrassBasePoint W L (P j.val.2))
      (identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))) (r j) (lift j)
      (lifts j) (add j) (by
        intro y z t u hy
        let a := identify (mapFieldPoints (f j) y)
        have hz : exp (z - log a) = 0 := by rw [map_sub, law, point j y z t u hy, sub_self]
        obtain ⟨m,hm⟩ := (exactness _).mp hz
        exact ⟨m, by rw [hm,add_comm]; exact (sub_add_cancel z (log a)).symm⟩)
      (chart j)) oriented
    r₀ w hw₀ hb stop ground X₀ g hg c kernel hc T models hk hw hC₀ hT₀ hE₀ hE₁ size p hp a haPos ha₀
#print axioms prescribed_analytic_scale
end Q484.Height
