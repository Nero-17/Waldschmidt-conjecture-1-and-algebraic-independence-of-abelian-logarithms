import Q484.JointCrystal.ManyPairRawPriced
import Q484.JointCrystal.ManyPairMovingFamilyTriple
import Q484.HeightFull.HValueJetLong
namespace Q484.JointCrystal.ManyNodeVectorModel
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division Q484.Height Q484.HeightGrid WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Q484.Height.SigmaPeriods Q484.Crystal Q484.CrystalFull Q484.Signed.Direct
variable {K F L k R : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field F] [NumberField F]
    [Algebra K F] [NontriviallyNormedField L] [IsUltrametricDist L] [CharZero L] [Field k] [DecidableEq k] [CommRing R]
    {N : ℕ} [NeZero N]
variable {S : Type} [Fintype S] [DecidableEq S] {n : ℕ}
local notation "Lab" => (fun _ : Option S × Fin 2 => Empty)
local notation "Vars" => (Unit × P Lab)
theorem manyPairRawFamilyXYZ [Algebra K L] {Y : Type}
    (M : Option S → ManyNodeVectorModel K)
    (W : Option S → WeierstrassCurve.Affine K) [∀ i, (W i).IsElliptic]
    (data : ∀ i, MarkedArchClassical (M i).E (M i).e (M i).s (M i).c ((W i).c₄/12))
    (φ : ∀ i, (M i).A.pointsOver F →+ Point ((markedShort ((W i).c₄/12) ((W i).c₆/216)).baseChange F))
    (inj : ∀ i, Function.Injective (φ i))
    (compat : ∀ i z x y h, φ i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ (M i).e ⁻¹ᵁ U K 2, pivotRatios (M i).e 2 z hy = ![x,y,1])
    (deg : ∀ i, (M i).E.degree = 1) (τ : F →ₐ[K] ℂ)
    (β : ∀ i, killedBy N ((M i).A.pointsOver F) ≃+ ZMod N × ZMod N)
    (σ : F →ₐ[K] L)
    (D : Option S → WeierstrassCurve k)
    (v : ∀ i, killedBy N ((W i).baseChange L).Point ≃+ killedBy N (D i).toAffine.Point)
    (card : ∀ i, Nat.card {P : (D i).toAffine.Point // N • P = 0} = N^2)
    (B : ∀ i, (D i).toAffine.Point → L) (law : ∀ i, JetModelSlopeLaw (D i) ((W i).baseChange L) (v i) (B i))
    (q : ∀ i, killedBy N ((markedShort ((W i).c₄/12) ((W i).c₆/216)).baseChange F).Point → killedBy N ((M i).A.pointsOver F))
    (P : Y → ManyNodePoints (fun i => markedShort ((W i).c₄/12) ((W i).c₆/216)) F N)
    (hq : ∀ i p, φ i (q i p).val = p.val)

    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (hN : ¬ p ∣ N)
    (integral : ∀ i, let E := (W i).baseChange L
      ‖E.a₁‖ ≤ 1 ∧ ‖E.a₂‖ ≤ 1 ∧ ‖E.a₃‖ ≤ 1 ∧ ‖E.a₄‖ ≤ 1 ∧ ‖E.a₆‖ ≤ 1)
    (y : Y) (ok : manyPairValid P y) (j : Option S × Fin 2) :
    let a := manyPairValues P (manyPairVectorFamily M (fun i => markedShort ((W i).c₄/12) ((W i).c₆/216)) β q P) y
    ‖σ (a.W j)‖ ≤ (p:ℝ)^2 ∧ ‖σ (a.W' j)‖ ≤ (p:ℝ)^2 ∧ ‖σ (a.B j)‖ ≤ (p:ℝ)^2 := by
  intro a
  let R := torsionProjection N (Point.map (W' := W j.1) σ)
      (torsionProjection N (entry75ShortBaseChange (W j.1) F).symm.toAddMonoidHom (P y j.1 j.2))
  let T := (v j.1 R).val
  have nt : T ≠ 0 := by
    intro ht
    have hh : v j.1 R = 0 := Subtype.ext ht
    have hr := (v j.1).injective (hh.trans (map_zero _).symm)
    have he : Point.map (W' := W j.1) σ
        ((entry75ShortBaseChange (W j.1) F).symm (P y j.1 j.2).val) = 0 :=
      congrArg Subtype.val hr
    have hz := Point.map_injective (W' := W j.1) σ (he.trans (map_zero _).symm)
    exact ok j.1 j.2 ((entry75ShortBaseChange (W j.1) F).symm.injective (hz.trans (map_zero _).symm))
  obtain ⟨hx,hy,hb⟩ := manyPairMovingFamilyTriple M W data φ inj compat deg τ β σ D v card B law q P hq y ok j T rfl
  obtain ⟨h1,h2,h3,h4,h6⟩ := integral j.1
  obtain ⟨xx,yy,bb⟩ := jet_torsion_xyz_long (D j.1) ((W j.1).baseChange L) (v j.1) (B j.1)
    (law j.1) p (RingHom.id L) (NeZero.pos N) hN (card j.1) h1 h2 h3 h4 h6 T (v j.1 R).property nt
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  dsimp only [a]
  rw [hx,hy,hb]
  exact ⟨xx,yy.trans (one_le_pow₀ hp),bb.trans (by nlinarith)⟩

theorem manyPairRawFamilyPriced (h : Fin n ≃ Letter S) (A : Option S → Polynomial K) (t : K)
    (p : ℕ) [Fact p.Prime] :
    let field := fun l => frameManyW (fun j => (A j.1).eval t) (fun _ j => Empty.elim j) (manyPairUnit h K l)
    ∃ (e : ℕ) (G : ℝ), 0 ≤ G ∧
    ∀ {F L k Y U₀ : Type} [Field F] [NumberField F] [Algebra K F]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CharZero L] [NormedAlgebra ℚ_[p] L]
    [Algebra K L] [Field k] [DecidableEq k] {N : ℕ} [NeZero N]
    (M : Option S → ManyNodeVectorModel K)
    (W : Option S → WeierstrassCurve.Affine K) [∀ i, (W i).IsElliptic]
    (data : ∀ i, MarkedArchClassical (M i).E (M i).e (M i).s (M i).c ((W i).c₄/12))
    (φ : ∀ i, (M i).A.pointsOver F →+ Point ((markedShort ((W i).c₄/12) ((W i).c₆/216)).baseChange F))
    (inj : ∀ i, Function.Injective (φ i))
    (compat : ∀ i z x y h, φ i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ (M i).e ⁻¹ᵁ U K 2, pivotRatios (M i).e 2 z hy = ![x,y,1])
    (deg : ∀ i, (M i).E.degree = 1) (τ : F →ₐ[K] ℂ)
    (β : ∀ i, killedBy N ((M i).A.pointsOver F) ≃+ ZMod N × ZMod N)
    (σ : F →ₐ[K] L)
    (D : Option S → WeierstrassCurve k)
    (v : ∀ i, killedBy N ((W i).baseChange L).Point ≃+ killedBy N (D i).toAffine.Point)
    (card : ∀ i, Nat.card {P : (D i).toAffine.Point // N • P = 0} = N^2)
    (B : ∀ i, (D i).toAffine.Point → L) (law : ∀ i, JetModelSlopeLaw (D i) ((W i).baseChange L) (v i) (B i))
    (q : ∀ i, killedBy N ((markedShort ((W i).c₄/12) ((W i).c₆/216)).baseChange F).Point → killedBy N ((M i).A.pointsOver F))
    (P : Y → ManyNodePoints (fun i => markedShort ((W i).c₄/12) ((W i).c₆/216)) F N)
    (hq : ∀ i p, φ i (q i p).val = p.val)

    (hN : ¬ p ∣ N)
    (integral : ∀ i, let E := (W i).baseChange L
      ‖E.a₁‖ ≤ 1 ∧ ‖E.a₂‖ ≤ 1 ∧ ‖E.a₃‖ ≤ 1 ∧ ‖E.a₄‖ ≤ 1 ∧ ‖E.a₆‖ ≤ 1)
    (y : Y) (f : U₀ → MvPolynomial Vars K)
    (J d bits : ℕ) (im : K) (_him : im^2 = -1)
    (_hd : ∀ u, (f u).totalDegree ≤ d)
    (_hf : ∀ u m, ∃ x y : ℤ, (2:K)^bits * (f u).coeff m = (x:K)+(y:K)*im)
    (u : U₀) (l : Fin n → ℕ) (_hl : ∑ i, l i ≤ J),
    let a := manyPairValues P (manyPairVectorFamily M (fun i => markedShort ((W i).c₄/12) ((W i).c₆/216)) β q P) y
    ‖σ (Q484.HeightFull.jetAtPoint (denom Lab) field f (point (manyPairValid P y) a) u l)‖ ≤
      (2:ℝ)^(((bits:ℝ)*Real.log 2+d*(2*Real.log p)+J*(G+e*(2*Real.log p)+Real.log p))/Real.log 2) := by
  intro field
  obtain ⟨e,b,_,hb,_,he,hF⟩ := manyPairMovingFieldPrice h (fun j => (A j.1).eval t)
  refine ⟨e,Real.log (max 1 ‖(b:ℚ_[p])‖⁻¹),Real.log_nonneg (le_max_left _ _),?_⟩
  intro F L k Y U₀ _ _ _ _ _ _ _ _ _ _ N _ M W _ data φ inj compat deg τ β σ D v card B law q P hq
    hN integral y f J d bits im him hd hf u l hl a
  exact manyPairRawNormAll p σ.toRingHom (manyPairValid P y) a (fun _ => rfl)
    (manyPairRawFamilyXYZ M W data φ inj compat deg τ β σ D v card B law q P hq p hN integral y)
    field f J d e bits _ (Real.log_nonneg (le_max_left _ _)) im him hd he hf
    (fun i j m => manyPairRawFieldDen p σ.toRingHom hb ((hF F).2.2.1 i j m)) u l hl

#print axioms manyPairRawFamilyPriced
#print axioms manyPairRawFamilyXYZ
end
end Q484.JointCrystal.ManyNodeVectorModel
