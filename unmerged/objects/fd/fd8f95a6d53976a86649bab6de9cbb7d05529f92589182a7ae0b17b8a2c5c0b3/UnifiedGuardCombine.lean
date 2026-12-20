import Q484.SignedDirection.UnifiedGuardDigits
import Q484.SignedDirection.UnifiedGuardPackingBig
open Q484.General Q484.Compression
open Q484.JointCrystal NumberField
open Q484.HeightGrid Q484.Upper Q484.ExtensionsFull Q484.MovingCompare
namespace Q484.SingleCrystal
open Q484.Quant Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial Real
open scoped Classical


open Filter Q484.TraceFull Q484.Scales
set_option linter.unusedVariables false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
open Q484.Crystal Q484.Height Q484.Division IsDedekindDomain
open Q484.CompareFull
open Q484.Stopping

theorem unifiedGuardCombine {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (k L₀ w bound : ℕ) (β γ δ c α r : ℝ) (precision degreeIndex : ℕ)
    (F : Type) [Field F] [NumberField F] [Algebra Base F] (receiving : Prop) :
    let scale := Q484.Scales.precision α precision degreeIndex / 2
    let s := gridS k precision
    let N := precision^k
    let x := gridY precision
    ∀
    {L : Type} [Field L] [NumberField L]
    [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    {H m : ℕ} {I₁ J₁ : Type} [Fintype I₁] [Fintype J₁] [DecidableEq I₁] [DecidableEq J₁]
    [Fintype (Col I₁ J₁)] [DecidableEq (Col I₁ J₁)]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (imag : L) (himag : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]

    (hB : 1 ≤ ((2:ℝ)^(precision^bound)))
    (hw : (2 : ℝ)^(scale * (smoothR precision)^(β + γ + 2)) + 2 / (2 : ℝ)^(2^(auxU k precision):ℕ) ≤ ((2:ℝ)^(precision^bound)))
    (hw' : (2 : ℝ)^(scale * (smoothR precision)^(β + γ + 2)) ≤ 2^(2^(auxU k precision):ℕ))
    {Copies : Type} [Fintype Copies] [DecidableEq Copies] {ρ : ℕ} {Γ : Type}
    (planar : PlanarInput Γ) (hs : 0 < m*s) (hu : 40 ≤ ((auxU k precision):ℝ)) (hsU : ((m*s : ℕ):ℝ) ≤ (auxU k precision))
    (hwidth : 0 < Fintype.card (sliceData H m N s))
    (pack : Packing (m*s) (Fintype.card (sliceData H m N s)) (auxU k precision) (Fintype.card Copies) (Fintype.card I) (Fintype.card J) ρ)
    {X : Type} [Fintype X] [DecidableEq X]
    {Z : Type}
    (P : ↥(primesOverFinset place (𝓞 F)) → Z → Matrix X X (MvPolynomial (MarkParam I₁ J₁) F))
    (raw₀ : Z → Matrix X X F) (degree : ℕ) (mass₀ local₀ prec₀ : ℝ)
    (D₀ : Ideal (𝓞 F))
    (pt : ∀ v, MarkParam I₁ J₁ → receiveField F prime place v)
    (denCost : ℝ)
    (jet : D₀ ≠ ⊥ ∧ normalizedLogNorm D₀ ≤ denCost ∧
      (∀ w l i j, (P w l i j).totalDegree ≤ degree) ∧
      (∀ w l i j, gridIdealClear D₀ (P w l i j)) ∧
      (∀ w (τ : F →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass τ 1 (P w l i j) ≤ mass₀) ∧
      (∀ v l i j, ‖algebraMap F (receiveField F prime place v) (raw₀ l i j)‖ ≤ (2:ℝ)^local₀) ∧
      (receiving → ∀ v l i j, localPair ((2:ℝ)^local₀) ((2:ℝ)^(-40*prec₀))
        (algebraMap F (receiveField F prime place v) (raw₀ l i j))
        (eval (pt v) (MvPolynomial.map (algebraMap F (receiveField F prime place v)) (P v l i j)))))
    (hm₀ : 0 ≤ local₀) (slack : local₀*k ≤ 40*(prec₀-scale))

    [NeZero N] {Rows Cols : Type}
    [Fintype Rows] [DecidableEq Rows] [Fintype Cols] [DecidableEq Cols]
    (W logCost : ℝ) (r₁ : ℕ) (B₁ b₁ gap : ℝ)
    (emb : F →ₐ[ℚ] ℂ)
    (rowEquiv : X ≃ Fin H × Rows) (f : (Fin m → Fin N) ↪ Cols)
    (A : Matrix Rows Cols ℂ) (D : Matrix Cols Rows ℂ)
    (hda : D * A = 1)
    (hA : ∀ i j, ‖A i j‖ ≤ (2:ℝ)^W) (hdA : ∀ i j, ‖D i j‖ ≤ (2:ℝ)^W)
    (hW : 0 ≤ W) (hH : 0 < H) (hmp : 0 < m)
    (hdim : Fintype.card X ≤ 2^((auxU k precision)/2)) (hn : m*s+1 ≤ auxU k precision)
    (arch cost : ℝ)
    (hraw : ∃ I : Ideal (𝓞 F), I ≠ ⊥ ∧ normalizedLogNorm I ≤ cost ∧
        (∀ z i j, IdealClears I (raw₀ z i j)) ∧
        ∀ z (σ : F →+* ℂ) i j, ‖σ (raw₀ z i j)‖ ≤ (2:ℝ)^arch)
    (harch : 0 ≤ arch)
    (hlog : ((k*(3*2^k):ℕ):ℝ)*((k:ℝ)*cost) ≤ logCost*Real.log 2)
    (hbound : ((k*(3*2^k):ℕ):ℝ)*((auxU k precision:ℝ)+(k:ℝ)*((auxU k precision:ℝ)+arch+1)+1) ≤ logCost),

    let d₀ := k*degree
    let mass := (max 1 mass₀)^k
    let localM := local₀*(k+1)
    let M := gridM (auxU k precision) ⌊W⌋₊
    let T := gridT (auxU k precision) ⌈logCost⌉₊
    let bits₀ := gridBits (auxU k precision) ⌊W⌋₊ ⌈logCost⌉₊
    let rank := coordinateRank H m N s x ((Fintype.card X:ℝ) / smoothR precision^10)
    let opBound := (1 + (Fintype.card X:ℝ)*mass)^(k*(3*2^k)) * (max 1 ((((auxU k precision)^100:ℕ)*((m*s+2)*(k*(3*2^k)*d₀))+1:ℕ):ℝ))^(k*(3*2^k)*d₀)
    let dim := Fintype.card X
    let bits := m*s
    let width := Fintype.card (sliceData H m N s)
    let family := planar.stations hs hu hsU
    let height := (precision:ℝ)*(smoothR precision)^c

    let size := (auxU k precision)^100*((bits+2)*(k*(3*2^k)*d₀))+1
    ∀ (digits : GuardBigDigits (L:=L) (k:=k) (precision:=precision) place P raw₀ degree W r₁ B₁ b₁ gap emb rowEquiv f A D I J Copies)
    (hlarge : 1 ≤ b₁ + gap) (hgap : 0 ≤ gap) (hB₁ : 0 ≤ B₁)
    (hcost : rank ≤ r₁)
    (hρ : ⌊(Fintype.card Copies:ℝ)*Fintype.card I*Fintype.card J*(((auxU k precision):ℝ)^500)⁻¹⌋₊ ≤ ρ)
    (hW₀ : W ≤ (precision:ℝ)*smoothR precision^r)
    (hlocal : localM ≤ (precision:ℝ)*smoothR precision^r)
    (hlog₀ : logCost ≤ (precision:ℝ)*smoothR precision^r)
    (hminor : (smoothR precision) ^ (-γ) * (Module.finrank ℚ L : ℝ) < 2)
    (hbit : (bits₀:ℝ) ≤ (precision:ℝ)*smoothR precision^r)
    (hDcost : denCost ≤ (Q484.Scales.precision α precision degreeIndex*smoothR precision^r) * Real.log 2)

    (base ext : ℕ)
    (hfield : Module.finrank ℚ F ≤ base*N^ext)
    (hdmark : Fintype.card (MarkParam I₁ J₁) ≤ w)
    (hbid : bits ≤ auxU k precision)
    (hsz₀ : size ≤ precision^L₀)
    (hmax : ((max bits₀ precision:ℕ):ℝ) ≤ (precision:ℝ)*smoothR precision^r)
    (budget : dim ≤ 2^(auxU k precision/2) → size ≤ precision^L₀ → bits ≤ auxU k precision →
      ((max bits₀ precision:ℕ):ℝ) ≤ (precision:ℝ)*smoothR precision^r →
      ∃ t : ℕ, 3 ≤ t ∧ max bits₀ precision ≤ t ∧ (t:ℝ) ≤ Q484.Scales.precision α precision degreeIndex * (smoothR precision)^r ∧
        opBound ≤ 2^t ∧ B₁ ≤ 2^t ∧ b₁+gap ≤ 2^t ∧
        gap ≤ (2:ℝ)^(-(scale*(smoothR precision)^δ) -
      (((t:ℝ)+((t*4:ℕ):ℝ))*((bits:ℝ)+1)+bits+t+2+((k*(3*2^k):ℕ):ℝ)+((t:ℝ)+t)*((k*(3*2^k):ℕ):ℝ))))
    (packing : ∀ (t : ℕ) (op : ℝ), max bits₀ precision ≤ t →
      (t:ℝ) ≤ Q484.Scales.precision α precision degreeIndex * (smoothR precision)^r →
      0 ≤ op → op ≤ 2^t →
      3 ≤ t ∧ 2*auxU k precision+2*M+T+1 ≤ t ∧ ((waveIndices x).card:ℝ) ≤ 2^t ∧
      (rank:ℝ) ≤ 2^t ∧ (dim:ℝ) ≤ 2^t ∧ (Fintype.card J:ℝ) ≤ 2^t ∧
    (          (Fintype.card X : ℝ)^(m*s+1) * (2^M + 2 / (2 : ℝ)^bits₀)^2 *
          (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) * ((2:ℝ)^logCost)) +
            (rank : ℝ) * (1 + 2 / (2 : ℝ)^bits₀) * (2^(2*(auxU k precision)+2*M+T+1) + 2 / (2 : ℝ)^bits₀))^(m*s) ≤ 1 + sqrt (Fintype.card ((Fin 3 → Fin bits → Fin 2) × (Fin 2 → Fin width))) *
          (2:ℝ)^height) ∧
    bits ≤ (auxU k precision) ∧ width ≤ 2^(auxU k precision) ∧ log width / log 2 ≤ (auxU k precision) ∧
     0 ≤ family.scale ∧ family.scale ≤ 3 ∧
    Fintype.card (Fin (Fintype.card Copies) × (I × J)) + Fintype.card (Fin ρ) ≤ 2^(2*(auxU k precision)^2) ∧
    (precision:ℝ) ≤ scale ∧ (((auxU k precision)^100:ℕ)*((m*s+2)*(k*(3*2^k)*d₀))+1) ≤ precision^L₀ ∧
    1 ≤ ((11:ℝ)*auxU k precision*t) ∧ ((base*N^ext:ℕ):ℝ) ≤ 2^((11:ℝ)*auxU k precision*t) ∧ width ≤ 2^(auxU k precision) ∧
    3*(bits:ℝ)+2*auxU k precision ≤ ((11:ℝ)*auxU k precision*t) ∧
    (Fintype.card X:ℝ)^(bits+1) * (2^M + 2 / (2:ℝ)^bits₀)^2 *
        (((waveIndices x).card:ℝ) * ((1 + 2 / (2:ℝ)^bits₀) * op) +
         (rank:ℝ) * (1 + 2 / (2:ℝ)^bits₀) * (2^(2*(auxU k precision)+2*M+T+1) + 2 / (2:ℝ)^bits₀))^bits + 1 ≤ 2^((11:ℝ)*auxU k precision*t) ∧
    ((11:ℝ)*auxU k precision*t) + 3 * ((auxU k precision)^100:ℕ) * ((11:ℝ)*auxU k precision*t) ≤ scale * (smoothR precision)^(β-1)),

    entry75GuardEstimatesBigBound prime place k L₀ w bound β γ δ c α r precision degreeIndex F receiving := by
  intro scale s N x L _ _ _ _ _ H m I₁ J₁ _ _ _ _ _ _ I J _ _ _ _ imag himag _
  intro hB hw hw' Copies _ _ ρ Γ planar hs hu hsU hwidth pack X _ _ Z P raw₀ degree mass₀ local₀ prec₀ D₀ pt denCost jet hm₀ slack
  intro nz Rows Cols _ _ _ _ W logCost r₁ B₁ b₁ gap emb rowEquiv f A D hda hA hdA hW hH hmp hdim hn arch cost hraw harch hlog hbound
  intro d₀ mass localM M T bits₀ rank opBound dim bits width family height size digits hlarge hgap hB₁ hcost hρ hW₀ hlocal hlog₀ hminor hbit hDcost
  intro base ext hfield hdmark hbid hsz₀ hmax budget packing
  obtain ⟨t,ht,hle,htop,hop,hbj,hlg,hgap'⟩ := budget hdim hsz₀ hbid hmax
  have ho : 0 ≤ opBound := by unfold opBound mass; positivity
  run_tac
    let ctx ← Lean.MonadLCtx.getLCtx
    for decl in ctx do
      let tt ← Lean.instantiateMVars decl.type
      if let some v := tt.find? (fun t => t.isFVar && !(ctx.contains t.fvarId!)) then
        let mut x := tt
        for _ in [:500] do
          if x.isForall || x.isLambda then
            x := if (x.bindingDomain!.find? (· == v)).isSome then x.bindingDomain! else x.bindingBody!
            continue
          if x.isLet then
            x := if (x.letValue!.find? (· == v)).isSome then x.letValue! else x.letBody!
            continue
          if x.isMData then
            x := x.consumeMData
            continue
          let mut found := false
          for y in x.getAppArgs do
            if y != v && (y.find? (· == v)).isSome then
              x := y
              found := true
              break
          if !found then break
        throwError "invalid {decl.userName} {v} {x}"
  obtain ⟨_,hexpt,hwave,hrank,hxd,hjd,hnum,ha,hb,hc,hd,he₁,hf,hg,hh,hsz,hfk,hw₁,hbt,hX,hcost'⟩ := packing t opBound hle htop ho hop
  obtain ⟨expand,hl,raw,hR,digitsOf,fiber,hmem,hrep,principal,hE,he⟩ := digits
  unfold entry75GuardEstimatesBigBound
  intro _ _ _ _ result run
  exact run (L:=L) (H:=H) (m:=m) (I₁:=I₁) (J₁:=J₁) (I:=I) (J:=J) imag himag hB hw hw'
    (Copies:=Copies) (ρ:=ρ) planar hs hu hsU hwidth pack P raw₀ degree mass₀ local₀ prec₀ D₀ pt denCost jet hm₀ slack expand hl raw hR
    (m₂:=precision) W logCost Prod.mk r₁ ((2:ℝ)^(precision^10)) B₁ b₁ gap (b₁+gap) digitsOf fiber hlarge hgap le_rfl hmem hrep hcost
    (by positivity) hB₁ hρ emb rowEquiv f A D hda hA hdA hW hH hmp hdim hn principal hE he arch cost hraw harch hlog hbound
    t ht htop hexpt hwave hrank hxd hjd hop le_rfl hbj hlg hgap' ⟨hnum,ha,hb,hc,hd,he₁,hf,hg,hh,hdmark⟩
    hW₀ hlocal hlog₀ hminor hbit hDcost (auxU k precision) (11*auxU k precision*t) hsz
    (le_trans (Nat.cast_le.mpr hfield) hfk) hw₁ hbt hX hcost'
#print axioms unifiedGuardCombine
end Q484.SingleCrystal
