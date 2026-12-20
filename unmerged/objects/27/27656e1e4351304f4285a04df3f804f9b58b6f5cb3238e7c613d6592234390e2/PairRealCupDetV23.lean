import Q484.Crystal.PairRealCupLocal23
import Q484.Crystal.ExceptionNeroFirstQuotientNatural
namespace Q484.Crystal
open Q484.CrystalFull NeroFirstCopy Q484.JointCrystal Q484.MixedSlots Q484.Height
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
set_option maxHeartbeats 2000000
variable {F K D α : Type} [Field F] [NumberField F] [Algebra F ℂ]
    [NormedField K] [CharZero K] [Algebra F K] [Ring D] [Algebra ℚ D]

def PairRealFourReduced23 (ρ : D →ₐ[ℚ] Frame K) (ζ j : D) (U : Frame K) (P₀ : Frame ℂ) : Prop :=
  ∀ goal : Prop, (∀
    (Λ q : ℤ × ℤ →+ ℂ)
    (Λ' q' : Fin 4 → ℤ × ℤ →+ ℂ)
    (inj : ∀ l, Function.Injective (Λ' l))
    (hΩ : (!![Λ (1,0),Λ (0,1);q (1,0),q (0,1)] : M₂).det = 2 * Real.pi * Complex.I)
    (hΩ' : ∀ l, (!![Λ' l (1,0),Λ' l (0,1);q' l (1,0),q' l (0,1)] : M₂).det = 2 * Real.pi * Complex.I)
    (A : Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (R : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ)

    (scale : ∀ l, (R l).map (Int.castRingHom ℚ) = (firstQuotientScale l : ℚ) • B l)
    (idx : ∀ l, (R l).det = (firstQuotientScale l : ℤ)^2)
    (lift : ∀ (l : Fin 4), ∀ x y : ℤ, algebraMap F ℂ ((firstQuotientScale l : F)*A l 0 0) * Λ (x,y) =
      Λ' l (R l 0 0*x + R l 0 1*y,R l 1 0*x + R l 1 1*y))
    (b : ∀ l, A l 0 1 = 0)
    (G : Type) (H : Fin 4 → Type)
    [AddCommGroup G] [∀ l, AddCommGroup (H l)]
    (ex : ℂ × ℂ →+ G) (ey : ∀ l, ℂ × ℂ →+ H l)
    (df : Fin 4 → (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ))
    (per : ∀ (l : Fin 4) z, ex z = 0 → ey l (df l z) = 0)
    (col₀ : ∀ l, df l (1,0) = (algebraMap F ℂ ((firstQuotientScale l : F)*A l 0 0),
        algebraMap F ℂ ((firstQuotientScale l : F)*A l 1 0)))
    (col₁ : ∀ l, df l (0,1) = (0,algebraMap F ℂ ((firstQuotientScale l : F)*A l 1 1)))
    (source : ∀ v, ex (Λ v,q v) = 0)
    (target : ∀ l z r, ey l (z,r) = 0 ↔ ∃ v, Λ' l v = z ∧ q' l v = r)
    (V : Fin 4 → Frame K)
    (natural : ∀ l, V l * ((firstQuotientScale l : F) • A l).map (algebraMap F K) =
      ρ (firstQuotientArrow (2*ζ+1) j l) * U)
    (small : ∀ l r c, V l r c ∈ fixedUniqueClosure (algebraMap F K)) (fixed : firstClosurePacket23 (m := 1) (fun l => V l.2) (2 * Real.pi * Complex.I)
      (fun l => !![Λ' l.2 (1,0),Λ' l.2 (0,1);q' l.2 (1,0),q' l.2 (0,1)])
      P₀ (fun l => A l.2) (fun l => B l.2) (algebraMap F K)), goal) → goal

set_option maxHeartbeats 4200000 in
theorem pairRealDetFour23 [IsAlgClosed K] (ρ : D →ₐ[ℚ] Frame K) (ζ j : D) (U : Frame K) (P₀ : Frame ℂ)
    (w : F) (hw : w^2 = -3) (hζ : ζ^2+ζ+1 = 0) (hj : j*ζ = ζ^2*j) (hs : j^2 = -1)
    (diag : ρ (2*ζ+1) = !![algebraMap F K w,0;0,-algebraMap F K w]) (detU : U.det = 1)
    (data : PairRealFourReduced23 (F := F) ρ ζ j U P₀) :
    PairRealFourLocal23 (F := F) ρ ζ j U P₀ := by
  intro goal useData
  refine data goal ?_
  intro Λ q Λ' q' inj hΩ hΩ' A B R scale idx lift b G H instG instH ex ey df per col₀ col₁ source target V natural small fixed
  refine useData Λ q Λ' q' inj hΩ hΩ' A B R scale idx lift b G H ex ey df per col₀ col₁ source target V natural ?_ small fixed

  let P : M₂ := !![Λ (1,0),Λ (0,1);q (1,0),q (0,1)]
  let T := fun l => (!![Λ' l (1,0),Λ' l (0,1);q' l (1,0),q' l (0,1)] : M₂)
  have pos (l : Fin 4) : 0 < firstQuotientScale l := by fin_cases l <;> decide
  have perEq (l : Fin 4) : (A l).map (algebraMap F ℂ) * P = T l * (B l).map (algebraMap ℚ ℂ) :=
    firstBostLie (algebraMap F ℂ) ex (ey l) (df l) (LinearEquiv.refl ℂ _) (LinearEquiv.refl ℂ _)
      (per l) (A l) (B l) (R l) (firstQuotientScale l) (pos l) (scale l) (col₀ l) (col₁ l)
      (b l) Λ q (Λ' l) (q' l) (inj l) (lift l) source (target l)
  have hB := fun l => firstIndex (R l) (B l) (firstQuotientScale l) (pos l) (scale l) (idx l)
  have hd : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hA := fun l => firstIntegral (algebraMap F ℂ) (A l) (B l) P (T l) _ hd
    hΩ (hΩ' l) (hB l) (perEq l)

  let σ := algebraMap F K
  have sq : (σ w)^2 = -3 := by rw [← map_pow, hw, map_neg, map_ofNat]
  have ne : σ w ≠ -σ w := by
    intro he
    have hz0 : σ w = 0 := by linear_combination he / 2
    rw [hz0] at sq
    norm_num at sq
  obtain ⟨_,anti,jsq⟩ := exceptionSpecialOriginN6 ζ j hζ hj hs
  obtain ⟨a,ha,swap,_⟩ := exceptionTwoReferenceN6 ρ (2*ζ+1) j
    ((pow_two j).symm.trans jsq) anti _ ne diag
  intro l
  have act := firstQuotientNatural ρ (2*ζ+1) j σ w a ha diag swap l σ U (V l) (A l) (natural l)
  have eq := congrArg Matrix.det act
  have detMap (M : Matrix (Fin 2) (Fin 2) F) (hm : M.det = 1) : (M.map σ).det = 1 :=
    (σ.map_det M).symm.trans (by rw [hm, map_one])
  have da := detMap (A l) (hA l)
  have dm := detMap _ (firstModeUnit w hw l)
  simp only [Matrix.det_mul, da, dm, detU, mul_one, one_mul] at eq
  simpa [Matrix.det_fin_two, ha] using eq
#print axioms pairRealDetFour23
end Q484.Crystal
namespace Q484.Crystal
open MulOpposite
open Q484.HeightFull Q484.Height.MarkedProjection
open scoped NumberField
open Filter Q484.Height Q484.General Q484.Main Q484.Scales Q484.Stopping Q484.Upper Q484.Criterion Q484.CrystalFull Q484.JointCrystal Module MvPolynomial
variable {K α κ γ : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

set_option maxHeartbeats 2200000
open NeroFirstCopy Q484.MixedSlots
theorem pairRealCupDetV23 [IsAlgClosed k] (flux : Q484.Spectral.fixedTerminalFlux Q484.OneEquation.ordinaryTargets) (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary) [IsAlgClosed K] [DecidableEq α] (p : ℕ) {F : Type} [Field F] [NumberField F] {Ω : Type} [Field Ω] [Algebra F Ω] [DecidableEq Ω] [Algebra Ω ℂ] [IsGalois F Ω] [Algebra F ℂ] [IsScalarTower F Ω ℂ] [CharZero Ω] [IsAlgClosed Ω] [Fact p.Prime] [Algebra F K] (root : F) (hroot : root^2 = -3) [NormedAlgebra ℚ_[p] K] {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ) (hp : p = 3)
    (E H : α → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)] [∀ i, Module ℚ (E i)] [∀ i, IsScalarTower ℚ K (E i)]
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, Module ℚ (H i)] [∀ i, IsScalarTower ℚ K (H i)]
    (w : ∀ i, Basis (Fin 2) K (E i)) (b : ∀ i, Basis (Fin 2) K (H i))
    (e : ∀ i, E i ≃ₗ[K] H i) {D : Type} [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    (ρ : ∀ i, D →ₐ[ℚ] Module.End K (E i))
    (basis : κ → D) (span : Submodule.span ℚ (Set.range basis) = ⊤)
    (coeff : α → κ → Matrix (Fin 2) (Fin 2) k)
    (action : ∀ i d j, e i (ρ i (basis d) ((e i).symm (b i j))) =
      ∑ a, algebraMap k K (coeff i d a j) • b i a)
    (L : ∀ i, Submodule K (E i)) (hL : ∀ i, L i = Submodule.span K {w i 0}) :
    ∀ (C : Type) [AddCommGroup C] [Module K C] [Module ℚ C] [IsScalarTower ℚ K C]
      (ref : Basis (Fin 2) K C) (ρ₀ : D →ₐ[ℚ] Module.End K C)
      (comparison : ∀ i, C ≃ₗ[K] E i)
      (natural : ∀ i d x, comparison i (ρ₀ d x) = ρ i d (comparison i x))
      (cup : C →ₗ[K] C →ₗ[K] K) (alt : ∀ x, cup x x = 0)
      (nz : cup (ref 0) (ref 1) ≠ 0)
      (localCup : ∀ i, E i →ₗ[K] E i →ₗ[K] K)
      (preserves : ∀ i x y, localCup i (comparison i x) (comparison i y) = cup x y)
      (normalized : ∀ i, localCup i (w i 0) (w i 1) = cup (ref 0) (ref 1)),
    let U := fun i => LinearMap.toMatrix (w i) ref (comparison i).symm.toLinearMap
    (∃ (R : D →ₐ[ℚ] Frame K) (ζ j : D),
      (∀ d, R d = LinearMap.toMatrix ref ref (ρ₀ d)) ∧
      ζ ^ 2 + ζ + 1 = 0 ∧ j * ζ = ζ ^ 2 * j ∧ j ^ 2 = -1 ∧
      R (2*ζ+1) = !![algebraMap F K root,0;0,-algebraMap F K root] ∧
      entry75LatticeExistence ∧ entry75ShortUniformization ∧ TraceTorsionCount.{0} 0 ∧
      ∃ (W : Fin 3 → WeierstrassCurve.Affine F) (_ : ∀ l, (W l).IsElliptic) (i₀ : Fin 3),
        (W i₀).a₁ = 0 ∧ (W i₀).a₂ = 0 ∧ (W i₀).a₄ = 0 ∧
      ∀ (d : ∀ l, CurveBetti (W l) Ω) (hi : ∀ l, LinearIndependent ℝ ![(d l).Λ (1,0),(d l).Λ (0,1)]),
        (∀ l, threeShiftParam d hi l) → (∀ l, 0 < ((d l).Λ (1,0) / (d l).Λ (0,1)).im) →
        (∀ l, (threeShiftPeriods d hi l).det = 2 * Real.pi * Complex.I) →
        ∀ i, PairRealFourReduced23 (F := F) R ζ j (U i) (threeShiftPeriods d hi i₀)) →
    ∀ i (x : E i), x ∈ L i → x ≠ 0 →
      ¬ ∃ (c : K) (a : Fin 2 → k), c ≠ 0 ∧
        ∀ j, (b i).dualBasis j (e i x) = c * algebraMap k K (a j) := by
  intro C hC hK hQ tower ref ρ₀ comparison natural cup alt nz localCup preserves normalized
  intro U three
  refine pairRealCupLocal23 (Ω := Ω) k flux seed p root hroot planes hp E H w b e ρ
    basis span coeff action L hL C ref ρ₀ comparison natural cup alt nz localCup preserves normalized ?_
  obtain ⟨R,ζ,j,readout,hζ,hj,hjj,diag,lat,uni,cnt,W,ell,i₀,h₁,h₂,h₄,geom⟩ := three
  refine ⟨R,ζ,j,readout,hζ,hj,hjj,diag,lat,uni,cnt,W,ell,i₀,h₁,h₂,h₄,?_⟩
  intro d hi param orient det i
  refine pairRealDetFour23 R ζ j (U i) _ root hroot hζ hj hjj diag ?_ (geom d hi param orient det i)
  have same (l : α) : cup ((comparison l).symm (w l 0)) ((comparison l).symm (w l 1)) = cup (ref 0) (ref 1) := by
    rw [← preserves l, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact normalized l
  have value := pairRealCupValuesN7 ref (LinearEquiv.refl K C) cup alt
    ((comparison i).symm (w i 0)) ((comparison i).symm (w i 1))
  change cup ((comparison i).symm (w i 0)) ((comparison i).symm (w i 1)) =
    pairRealAreaN7 ref ((comparison i).symm (w i 0)) ((comparison i).symm (w i 1)) *
      cup (ref 0) (ref 1) at value
  have h := (exceptionCrystalAction (w i) ref (comparison i) (LinearEquiv.refl K C)
    (fun d => ρ₀ d) (pairRealAreaN7 ref) (pairRealAreaAltN7 ref)
    (pairRealAreaNormN7 ref) (by
      apply mul_right_cancel₀ nz
      rw [one_mul]
      exact value.symm.trans (same i))).1
  exact h

#print axioms pairRealCupDetV23
end Q484.Crystal



