import Q484.SingleCrystal.DyadicStreamLetterExpansion
import Q484.Upper.TowerAlphabet
import Q484.MixedFull.ProductJet
namespace Q484.SingleCrystal
open Q484.HeightGrid Q484.General Q484.Local Q484.Upper Q484.Smooth Q484.Compression Q484.Tensor Q484.Readout
open Q484.CompareFull Q484.Corners Q484.TraceNext Q484.Crystal Q484.Criterion Q484.Spectral Q484.Mixed Q484.MovingCompare
open NumberField MvPolynomial
open scoped Classical
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Q484.Arch

theorem streamShiftEval {d J : ℕ} {G K V : Type} [DecidableEq G] [Field K]
    (π : Equiv.Perm G) (y : V → K) (poly : G → (Fin d → ℕ) → MvPolynomial V K) :
    (waveShear (productPerm d J π) (productJet J poly)).map (eval y) =
      productJet J (fun x j => eval y (poly (π x) j)) := by
  ext i j : 1
  simp only [Matrix.map_apply, waveShear, Matrix.submatrix_apply, productPerm,
    Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, productJet, shiftedJet, Matrix.of_apply,
    globalJetOrder, Equiv.coe_fn_mk, Equiv.Perm.one_apply, Equiv.apply_eq_iff_eq]
  rw [apply_ite (eval y), map_zero]
  congr 1 <;> apply Subsingleton.elim

theorem streamUnitJet {d J : ℕ} {G K : Type} [DecidableEq G] [Field K] :
    productJet (d:=d) J (fun (_ : G) i => if i = 0 then (1:K) else 0) = 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩ : 1
  simp only [productJet,shiftedJet,Matrix.of_apply,globalJetOrder,Equiv.coe_fn_mk,
    Equiv.Perm.one_apply,Matrix.one_apply,Prod.mk.injEq]
  by_cases h : i = j
  · subst j
    simp
  · by_cases hl : j.val ≤ i.val
    · have hn : i.val - j.val ≠ 0 := fun he => h (Subtype.ext (le_antisymm (tsub_eq_zero_iff_le.mp he) hl))
      simp [hn,h]
    · simp [hl,h]

theorem streamPureExpansion {k d N : ℕ} [NeZero N] {β G K Vars : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (π : Equiv.Perm G)
    (poly : BoundedFrequency d m → G → (Fin d → ℕ) → MvPolynomial Vars K)
    (w : (Fin k → Fin d) → MvPolynomial Vars K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)
    {slots : ℕ} {I : Type} (idx : Fin slots ≃ Fin k × β × Fin d)
    (pick : I → Fin k → β × Fin d) (t₀ : I) (y : Vars → K)
    (slot : I → Fin k ↪ Fin slots)
    (W : ↥(allSelections (Fin k) (β × Fin d)) →
      ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β) → K)
    (τ : K →+* ℂ) (direction : (Fin k → Fin d) → ℂ)
    (hw : ∀ i, τ (eval y (w i)) = direction i)
    (hW : ∀ i j, τ (W i j) = expandMatrix (fullSelectionIndices (Fin k) (β × Fin d))
      (fullDirectionMatrix β direction) i j) :
    let op := fun u => waveShear (productPerm d J₀ π) (productJet J₀ (poly u))
    let base := fun a => (modelReplacement P full m J J₀ (fun _ => op) w χ ζ q a).map (eval y)
    let coeff := fun z : (I × RawDigit k) × (Fin k × β) =>
      Sum.elim (fun f => if z.2.2 = (pick z.1.1 z.2.1).1 then
        fun x j => eval y (poly (activeFrequency (m:=m) idx (pick z.1.1) f z.2) (π x) j)
        else fun (_ : G) i => if i = 0 then (1:K) else 0)
        (fun _ => fun (_ : G) i => if i = 0 then (1:K) else 0) z.1.2
    (fun l => ((rawExpansion (m:=m) idx pick t₀ l).map base).prod) =
      letterBlocks P full m J J₀ (towerLetter slot) towerSign
        (fun z => productJet J₀ (coeff z)) W χ ζ q := by
  intro op base coeff
  have he : movingDirection β (fun i => eval y (w i)) = W := by
    have hm := movingDirection_map β (fun i => eval y (w i)) τ
    rw [show (fun i => τ (eval y (w i))) = direction from funext hw, movingDirection_complex] at hm
    funext i j
    exact τ.injective ((congrFun (congrFun hm i) j).trans (hW i j).symm)
  refine (streamLetterExpansion P full m J J₀ op w χ ζ q idx pick t₀ y).trans ?_
  rw [he]
  funext ⟨t,l⟩
  cases l with
  | inr s => rfl
  | inl f =>
    simp only [towerLetter,Sum.map_inl,letterBlocks,Sum.elim_inl]
    congr 1
    funext a
    congr 1
    funext r
    simp only [coeff,Sum.elim_inl,jointFactors,op]
    split
    · exact streamShiftEval π y _
    · exact streamUnitJet.symm

#print axioms streamPureExpansion
end Q484.SingleCrystal
