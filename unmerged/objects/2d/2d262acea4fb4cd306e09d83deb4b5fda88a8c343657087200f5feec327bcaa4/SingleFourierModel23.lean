import Q484.SignedFull.SplitLocalModel
namespace Q484.CompareFull.Split
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 14000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

variable {F G : Type} [Field F] [Group G] [Fintype G] [DecidableEq G]

variable {k d m : ℕ} [NeZero (m^k)]
local notation "β" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × β)
local notation "A₀" => (JetIndex d (jetOrder m) × G)

theorem LocalModel.fourierShift23
    {D E : ℝ} {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
    {direction : (Fin k → Fin d) → ℂ} {τ : F →+* ℂ}
    {q : R₀ → G → Fin d → ZMod (m^k)} {χ : R₀ → G → G →* Fˣ}
    {h₀ : (Fin k → Fin d) → F} {ζ : F}
    {left : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F}
    (model : LocalModel D E target power K Cside C g direction τ q χ h₀ ζ left)
    (perm δ : Equiv.Perm G) (g' : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (hc : ∀ r c y, χ r c (perm y) = χ r (δ c) y)
    (hf : ∀ (κ : (ZMod (m^k))ˣ) r c,
      globalFrequencies κ (↑g'⁻¹) q r (δ c) = globalFrequencies κ (↑g⁻¹) q r c) :
    let p := Equiv.prodCongr (Equiv.refl (JetIndex d (jetOrder m))) perm
    LocalModel D E target power K Cside C g' direction τ q χ h₀ ζ
      (fun r u => (left r u).submatrix p p) := by
  intro p
  obtain ⟨κ,M,V,B,Cell,cell,mat,hκ,hVM,hdir,hh,hM,hV,hB,hsize,hcell,hblock,hnorm,hmodel⟩ := model
  let b := Equiv.prodCongr (Equiv.refl (JetIndex d (jetOrder m))) δ.symm
  have hq r c : globalFrequencies κ (↑g'⁻¹) q r c =
      globalFrequencies κ (↑g⁻¹) q r (δ.symm c) := by
    simpa using hf κ r (δ.symm c)
  have hchar r c y : localCharacter τ (χ r) (δ.symm c) (perm y) =
      localCharacter τ (χ r) c y := by
    change Units.map τ.toMonoidHom (χ r (δ.symm c) (perm y)) = _
    rw [hc,Equiv.apply_symm_apply]
    rfl
  refine ⟨κ,M,V,B,Cell,(fun r i => cell r (b i)),(fun r u => (mat r u).submatrix b b),
    hκ,hVM,hdir,hh,hM,hV,hB,hsize,?_,fun r u i j => hblock r u (b i) (b j),
    fun r u i j => hnorm r u (b i) (b j),?_⟩
  · intro r x y h j
    simp only [singleFreq,hq]
    exact hcell r (b x) (b y) h j
  intro r u U' W'
  let U := simplexSampleU (RingHom.id ℂ) (localCharacter τ (χ r)) (jetOrder m) (M r.1)
    (globalFrequencies κ (↑g⁻¹) q r)
  let W := simplexSampleD (RingHom.id ℂ) (localCharacter τ (χ r)) (jetOrder m) (V r.1)
    (globalFrequencies κ (↑g⁻¹) q r)
  have hU : U' = U.submatrix p b := by
    apply Matrix.ext
    intro i j
    simp only [U',U,simplexSampleU,multiSampleU,simplexP,b,p,hq,hchar,Matrix.of_apply,Matrix.submatrix_apply,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,Equiv.refl_apply]
  have hW : W' = W.submatrix b p := by
    apply Matrix.ext
    intro i j
    simp only [W',W,simplexSampleD,multiSampleD,simplexQ,b,p,hq,hchar,Matrix.of_apply,Matrix.submatrix_apply,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,Equiv.refl_apply]
  obtain ⟨L,err,he,hr,he'⟩ := hmodel r u
  refine ⟨L.submatrix p p,err.submatrix p p,?_,by rw [Matrix.rank_submatrix]; exact hr,
    fun i j => he' (p i) (p j)⟩
  rw [hU,hW,← Matrix.submatrix_mul_equiv,← Matrix.submatrix_mul_equiv]
  exact congrArg (fun Z : Matrix A₀ A₀ ℂ => Z.submatrix p p) he

#print axioms LocalModel.fourierShift23
end Q484.CompareFull.Split



