import U4ActualIntersectionBudget
import Q484.CompareFull.Orbit
namespace Q484.CompareFull
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384



open Q484.ShiftU4 Q484.Stopping
noncomputable section
variable {k d b N : ℕ}

def n3Space (f : (Fin k → Fin d) ≃ Fin b) (W : Submodule ℚ (Fin b → ℚ)) :=
  W.comap (show ((Fin k → Fin d) → ℚ) →ₗ[ℚ] (Fin b → ℚ) from
    { toFun := fun x i => x (f.symm i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl })

def n3Integers (f : (Fin k → Fin d) ≃ Fin b) (W : Submodule ℚ (Fin b → ℚ)) :
    rationalIntegerPoints W ≃ₗ[ℤ] lattice (n3Space f W) where
  toFun x := ⟨fun a => x.val (f a), by
    change (fun i => (x.val (f (f.symm i)) : ℚ)) ∈ W
    simp only [Equiv.apply_symm_apply]
    exact x.property⟩
  invFun x := ⟨fun i => x.val (f.symm i), x.property⟩
  left_inv x := by apply Subtype.ext; funext i; exact congrArg x.val (f.apply_symm_apply i)
  right_inv x := by apply Subtype.ext; funext i; exact congrArg x.val (f.symm_apply_apply i)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem n3BasisPull (f : (Fin k → Fin d) ≃ Fin b) (W : Submodule ℚ (Fin b → ℚ))
    (v : Module.Basis (Fin (Module.finrank ℚ W)) ℤ (rationalIntegerPoints W)) :
    (∀ j a, ((v.map (n3Integers f W)) j).val a = (v j).val (f a)) ∧
    (∏ j, ‖((v.map (n3Integers f W)) j).val‖) = originalIntegerCost v := by
  refine ⟨fun _ _ => rfl, Finset.prod_congr rfl ?_⟩
  intro j _
  change ‖fun a => (v j).val (f a)‖ = ‖fun i => ((v j).val i : ℝ)‖
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro a
    simpa only [Int.norm_cast_real] using
      norm_le_pi_norm (fun i => ((v j).val i : ℝ)) (f a)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [Int.norm_cast_real,Equiv.apply_symm_apply] using
      norm_le_pi_norm (fun a => (v j).val (f a)) (f.symm i)

def n3Residue (f : (Fin k → Fin d) ≃ Fin b) (N : ℕ) :
    ((Fin k → Fin d) → ZMod N) ≃+ ((Fin b → ℤ) ⧸ (reduceCoords b N).ker) :=
  (show ((Fin k → Fin d) → ZMod N) ≃+ (Fin b → ZMod N) from
    { toFun := fun x i => x (f.symm i)
      invFun := fun x a => x (f a)
      left_inv := by intro x; funext a; simp
      right_inv := by intro x; funext i; simp
      map_add' := by intros; rfl }).trans (coordEquiv b N).symm

theorem n3Index (f : (Fin k → Fin d) ≃ Fin b) (W : Submodule ℚ (Fin b → ℚ))
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N)) :
    (S.map (n3Residue f N).toAddMonoidHom ⊔
      (integralPart W).map (QuotientAddGroup.mk' (reduceCoords b N).ker)).index =
    (S ⊔ (lattice (n3Space f W)).toAddSubgroup.map (reduceIntegral N)).index := by
  have eq (x : (Fin k → Fin d) → ℤ) :
      n3Residue f N (reduceIntegral N x) =
        QuotientAddGroup.mk' (reduceCoords b N).ker (fun i => x (f.symm i)) := by
    apply (coordEquiv b N).injective
    change coordEquiv b N ((coordEquiv b N).symm (reduceCoords b N (fun i => x (f.symm i)))) = _
    rw [AddEquiv.apply_symm_apply]
    rfl
  have h : ((lattice (n3Space f W)).toAddSubgroup.map (reduceIntegral N)).map
      (n3Residue f N).toAddMonoidHom =
      (integralPart W).map (QuotientAddGroup.mk' (reduceCoords b N).ker) := by
    ext y
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨fun i => x (f.symm i),hx,(eq x).symm⟩
    · rintro ⟨x,hx,rfl⟩
      let z := n3Integers f W ⟨x,hx⟩
      refine ⟨_,⟨z.val,z.property,rfl⟩,?_⟩
      change n3Residue f N (reduceIntegral N z.val) = _
      rw [eq]
      exact congrArg (QuotientAddGroup.mk' (reduceCoords b N).ker)
        (funext fun i => congrArg x (f.apply_symm_apply i))
  rw [← h,← AddSubgroup.map_sup]
  exact AddSubgroup.index_map_equiv _ (n3Residue f N)

def n3Actual {G : Type} {m : ℕ} (f : (Fin k → Fin d) ≃ Fin (d ^ k))
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (m ^ k)))
    (g : G → (Matrix (Fin d) (Fin d) (ZMod (m ^ k)))ˣ)
    (direction : Fin d → ℂ) (D η : ℝ) (γ : G) : Prop :=
  ∃ W : Submodule ℚ (Fin (d ^ k) → ℚ), 0 < Module.finrank ℚ W ∧
    D ^ (η + 2 * exponent d k * k * Module.finrank ℚ W) *
      ZLattice.covolume (realIntegerPoints W) ≤
        (((relabelGroup (g γ) S).map (n3Residue f (m ^ k)).toAddMonoidHom ⊔
          (integralPart W).map (QuotientAddGroup.mk' (reduceCoords (d ^ k) (m ^ k)).ker)).index : ℝ) ∧
    Metric.infDist
      (WithLp.toLp 2 (fun j : Fin k → Fin d => ∏ r, direction (j r)) :
        EuclideanSpace ℂ (Fin k → Fin d))
      (complexSpace (n3Space f W) : Set (EuclideanSpace ℂ (Fin k → Fin d))) ≤
        (2 : ℝ) ^ (-2 * ((m : ℝ) * D ^ (2 * exponent d k)))

/- N3Moving 非恒等共轭计数调用位。用原层级的 targets、data、ext、flux、seed
及增长估计消去下述同名参数。逐 γ 的 model 由原 PhysicalAt 实现给出，
固定 f 贯穿实际交格、距离、模群及基的坐标识别。 -/
def N3ActualEstimate (M : ℕ → ℕ) (D : ℕ → ℝ) (k d e : ℕ) (f : (Fin k → Fin d) ≃ Fin (d ^ k)) (C : ℝ)
    (len power : ℕ) (η E z K₀ C₀ : ℝ) (initial : ℕ → ℝ) (j : ℕ) : Prop :=
    let U := auxU k (M j)
    let u := (U:ℝ)
    let radius := smoothR (M j)
    ∀ (B F : Type) [Field B] [NumberField B] [Field F] [NumberField F]
    [Algebra B F] [IsScalarTower ℚ B F] [Fintype (F ≃ₐ[B] F)]
    (m n N ℓ : ℕ)
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (M j:ℝ)^e)
    (fw : Q484.Local.complexBallApproximation F)
    (samples : SliceArray n m N ℓ F)
    (G : Ideal (𝓞 F)) (hG : G ≠ ⊥)
    (clear : ∀ i j, IdealClears G (readMatrix samples (i,j))) (H : ℝ)
    (height : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm G / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (readMatrix samples (i,j))‖) ≤ H)
    (hH : normalizedLogNorm G / Real.log 2 ≤ H)
    (hOrig : H ≤ (M j:ℝ) * radius^C)
    (σ₀ : F →ₐ[ℚ] ℂ) (imag : B) (hi : (σ₀ (algebraMap B F imag)).im ≠ 0)
    (X : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (ReadIndex n m N ℓ))
    (hx : ∀ σ i j, X σ (i,j) = σ (readMatrix samples (i,j)))
    (Z : EuclideanSpace ℂ (ReadIndex n m N ℓ))
    (hz : ∀ i j, Z (i,j) = stationIdentity i j)
    (approx : ‖X σ₀ - Z‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z‖)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (M j ^ k)))
    (g : (F ≃ₐ[B] F) → (Matrix (Fin d) (Fin d) (ZMod (M j ^ k)))ˣ)
    (direction : Fin d → ℂ)
    (model : ∀ γ : F ≃ₐ[B] F, γ ≠ 1 →
      PhysicalAt k d len (M j) (D j) E z (initial j) none power K₀ C₀ (relabelGroup (g γ) S)
        (fun a => ∏ r, direction (a r)) (samples.map (orbitEmbedding σ₀ γ))),
    ((Finset.univ.filter (fun γ : F ≃ₐ[B] F =>
      γ ≠ 1 ∧ n3Actual (m := M j) f S g direction (D j) η γ)).card : ℝ) <
        D j ^ (-exponent d k) * (Module.finrank ℚ F : ℝ)

theorem n3ActualOrbitIntersection {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d)
    (f : (Fin k → Fin d) ≃ Fin (d ^ k)) (e : ℕ) (C : ℝ)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (len power : ℕ) (η E z c K₀ C₀ : ℝ) (initial : ℕ → ℝ)
    (hη : 0 < η) (hz : 41 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E)
    (hc : ((2*(k+65):ℕ):ℝ) ≤ c) (hzc : 10*c ≤ z) (hC₀ : 0 ≤ C₀)
    (hinit : ∀ b : ℝ, initial =o[atTop] (fun i => (auxU k (M i):ℝ)^(-b))) :
    ∀ᶠ j in atTop, N3ActualEstimate M D k d e f C len power η E z K₀ C₀ initial j := by

  obtain ⟨hp,hu⟩ := u4ActualIntersectionBudget hη (d ^ k)
  filter_upwards [hd.eventually hu, orbitEstimate hm hd hr hl hk hdim e C targets data
    ext flux seed len power (η / 2) E z c K₀ C₀ initial hp hz hE hc hzc hC₀ hinit]
    with j budget bound
  unfold N3ActualEstimate
  intro U u radius B F _ _ _ _ _ _ _ m n N ℓ hfield fw samples G hG clear H height hH hOrig
    σ₀ imag hi X hx Z hz₀ approx S g direction model
  have h := bound B F m n N ℓ hfield fw samples G hG clear H height hH hOrig
    σ₀ imag hi X hx Z hz₀ approx S g direction model
  refine lt_of_le_of_lt (Nat.cast_le.mpr (Finset.card_le_card ?_)) h
  intro γ hγ
  obtain ⟨huγ,hne,W,hw,hvol,hclose⟩ := Finset.mem_filter.mp hγ
  refine Finset.mem_filter.mpr ⟨huγ,hne,n3Space f W,?_,hclose⟩
  obtain ⟨v,hv⟩ := (budget W (exponent d k) (M j) k
    ((relabelGroup (g γ) S).map (n3Residue f (M j ^ k)).toAddMonoidHom)).2.2.2 hvol
  refine ⟨Module.finrank ℚ W,hw,v.map (n3Integers f W),?_⟩
  rw [(n3BasisPull f W v).2,← n3Index f W]
  exact hv

#print axioms n3BasisPull
#print axioms n3Index
#print axioms n3ActualOrbitIntersection
end
end Q484.CompareFull
