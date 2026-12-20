import Q484.HeightFull.TwistComplex
import Q484.HeightFull.FrequencyModel
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open scoped Classical
namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Geometry Q484.Height.IntegralTorus
noncomputable section
variable {I J : Type}

def twistPeriods (Λ quasi : ℤ × ℤ →+ ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Λ (1,0), Λ (0,1); quasi (1,0), quasi (0,1)]

theorem twistPeriods_det (Λ quasi : ℤ × ℤ →+ ℂ)
    (oriented : Λ (1,0) * quasi (0,1) - Λ (0,1) * quasi (1,0) = 2 * Real.pi * Complex.I) :
    (twistPeriods Λ quasi).det = twistTau := by
  rw [Matrix.det_fin_two]
  exact oriented

def twistLiftColumns (z t : I → ℂ) (i : I) : Fin 2 → ℂ := ![z i,t i]

def twistLiftGamma (row : J → I) (t : I → ℂ) (q V : J → ℂ) (j : J) :=
  Complex.log (V j) + t (row j) * q j

theorem twistLiftGamma_iff (row : J → I) (t : I → ℂ) (q V gamma : J → ℂ)
    (nz : ∀ j, V j ≠ 0) :
    (∀ j, Complex.exp (gamma j - t (row j) * q j) = V j) ↔
      ∃ a : J → ℤ, ∀ j, gamma j = twistLiftGamma row t q V j + a j * twistTau := by
  constructor
  · intro h
    have eq (j : J) : Complex.exp (gamma j - t (row j) * q j - Complex.log (V j)) = 1 := by
      rw [Complex.exp_sub,h,Complex.exp_log (nz j),div_self (nz j)]
    choose a ha using fun j => Complex.exp_eq_one_iff.mp (eq j)
    refine ⟨a, fun j => ?_⟩
    unfold twistLiftGamma twistTau
    rw [← ha j]
    ring
  · rintro ⟨a,ha⟩ j
    rw [ha,twistLiftGamma,show Complex.log (V j) + t (row j) * q j + a j * twistTau -
        t (row j) * q j = Complex.log (V j) + a j * twistTau by ring,
        Complex.exp_add,Complex.exp_log (nz j),twistTau,Complex.exp_eq_one_iff.mpr ⟨a j,rfl⟩,mul_one]

set_option maxHeartbeats 2000000 in
theorem twist_value_mark [LinearOrder I] [Fintype I]
    {K L : Type} [Field K] [Field L] [Algebra K L]
    {G B : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    {E A : Type} [AddCommGroup E] [AddCommGroup A]
    (identify : fieldRows B L ≃+ E) (incE : E → A) (u : ℂ →+ A)
    (Rstar : fieldRows G L) (P : I → E)
    (proj : (fun k => identify (mapFieldPoints (arrow ≫ Pi.π (fun _ : I => B) k) Rstar)) = P)
    {Cplx : PairIndex I → Type} [∀ j, AddCommGroup (Cplx j)]
    (embed : ∀ j, fieldRows (S j) L →+ Cplx j)
    (baseC : ∀ j, Cplx j →+ A)
    (compat : ∀ j y, baseC j (embed j y) = incE (identify (mapFieldPoints (f j) y)))
    (value : ∀ j, Cplx j → ℂ → ℂ)
    (nz : ∀ j y z, u z = baseC j y → value j y z ≠ 0)
    (z : I → ℂ) (hz : ∀ i, u (z i) = incE (P i)) :
    ∀ j : PairIndex I, value j (embed j (mapFieldPoints (v ≫ Pi.π S j) Rstar)) (z j.val.1) ≠ 0 := by
  intro j
  apply nz
  have hf : arrow ≫ Pi.π (fun _ : I => B) j.val.1 = (v ≫ Pi.π S j) ≫ f j := by
    simpa only [fibreBaseArrow,fibreTupleArrow,Category.assoc,Pi.lift_comp_π] using
      congrArg (fun a => a ≫ Pi.π (fun _ : PairIndex I => B) j) sq.w
  rw [compat,hz,← proj]
  apply congrArg incE
  apply congrArg identify
  change Additive.ofMul (Rstar.toMul ≫ arrow ≫ Pi.π (fun _ : I => B) j.val.1) =
    Additive.ofMul ((Rstar.toMul ≫ v ≫ Pi.π S j) ≫ f j)
  rw [hf,Category.assoc Rstar.toMul]

theorem twist_direction_of_value (Λ quasi : ℤ × ℤ →+ ℂ)
    (oriented : Λ (1,0) * quasi (0,1) - Λ (0,1) * quasi (1,0) = 2 * Real.pi * Complex.I)
    (row col : J → I) (e : ℂ) (z t : I → ℂ) (χ q V : J → ℂ) (nz : ∀ j, V j ≠ 0)
    (a : J → ℤ) :
    let gamma := fun j => twistLiftGamma row t q V j + a j * twistTau
    let Ω := twistPeriods Λ quasi
    let b := twistLiftColumns z t
    let w := twistStoppedVector row col e Ω b gamma 0
    (∀ j, Complex.exp (gamma j - t (row j) * q j) = V j) ∧
      twistComparison Ω row b χ q gamma twistTau (twistV Ω b) (-gamma) Ω.adjugate Ω.adjugate ∧
      w .scalar ≠ 0 ∧ (∀ j, w (.center j) = gamma j) := by
  intro gamma Ω b w
  have ho := twistPeriods_det Λ quasi oriented
  obtain ⟨hs,_,hc,_⟩ := twist_stopped_coordinates row col e Ω ho b gamma 0
  refine ⟨(twistLiftGamma_iff row t q V gamma nz).mpr ⟨a,fun _ => rfl⟩,?_,
    hs.trans_ne Q484.Mixed.complexTorusPeriod_ne,fun j => by simpa using hc j⟩
  simpa only [sub_zero,add_zero] using twist_complex_direction Ω ho row b χ q gamma 0

theorem twist_marked_input (Λ quasi : ℤ × ℤ →+ ℂ)
    (oriented : Λ (1,0) * quasi (0,1) - Λ (0,1) * quasi (1,0) = 2 * Real.pi * Complex.I)
    (row col : J → I) (z s : I → ℂ) (ζ : ℂ → ℂ) (q V : J → ℂ) (nz : ∀ j, V j ≠ 0)
    (a : J → ℤ) :
    let t := fun i => ζ (z i) - 1 / s i
    let gamma := fun j => twistLiftGamma row t q V j + a j * twistTau
    let Ω := twistPeriods Λ quasi
    let b := twistLiftColumns z t
    let w := twistStoppedVector row col 1 Ω b gamma 0
    (∀ i, t i - ζ (z i) = -(1 / s i)) ∧
    (∀ j, Complex.exp (gamma j - t (row j) * q j) = V j) ∧
      twistComparison Ω row b (ζ ∘ q) q gamma twistTau (twistV Ω b) (-gamma) Ω.adjugate Ω.adjugate ∧
      w .scalar ≠ 0 ∧ (∀ j, w (.center j) = gamma j) := by
  intro t gamma Ω b w
  exact ⟨fun i => by unfold t; ring,
    twist_direction_of_value Λ quasi oriented row col 1 z t (ζ ∘ q) q V nz a⟩

#print axioms twist_marked_input
#print axioms twist_value_mark
#print axioms twist_direction_of_value
end
end Q484.Height
