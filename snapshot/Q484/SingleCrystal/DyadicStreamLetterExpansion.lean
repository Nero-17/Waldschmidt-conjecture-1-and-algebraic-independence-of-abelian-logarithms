import Q484.SingleCrystal.DyadicStreamModelFiber
import Q484.Upper.LetterBlocks
namespace Q484.SingleCrystal
open Q484.HeightGrid Q484.General Q484.Local Q484.Upper Q484.Smooth Q484.Compression Q484.Tensor Q484.Readout
open Q484.CompareFull Q484.Corners Q484.TraceNext Q484.Crystal Q484.Criterion Q484.Spectral Q484.Mixed Q484.MovingCompare
open NumberField MvPolynomial
open scoped Classical
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

theorem streamLetterExpansion {k d N : ℕ} [NeZero N] {β G K Vars : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (op : BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (w : (Fin k → Fin d) → MvPolynomial Vars K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)
    {slots : ℕ} {I : Type} (idx : Fin slots ≃ Fin k × β × Fin d)
    (pick : I → Fin k → β × Fin d) (t₀ : I) (y : Vars → K) :
    let base := fun a => (modelReplacement P full m J J₀ (fun _ => op) w χ ζ q a).map (eval y)
    let left := fun (_ : Fin k × β) u => (op u).map (eval y)
    let sign := fun l : I × RawDigit k => Sum.elim (fun _ => (1:ℤ)) (fun b => (rawSign b).val) l.2
    let Z := fun z : (I × RawDigit k) × (Fin k × β) =>
      Sum.elim (fun f => jointFactors idx (pick z.1.1) left f z.2) (fun _ => 1) z.1.2
    (fun l => ((rawExpansion (m:=m) idx pick t₀ l).map base).prod) =
      letterBlocks P full m J J₀ Prod.snd sign Z (movingDirection β (fun i => eval y (w i))) χ ζ q := by
  intro base left sign Z
  let right := jetRight χ q full J J₀ (movingDirection β (fun i => eval y (w i))) ζ P m
  have hb : base = singleLetters (RetainedBox full m J) (Subtype P) left right := by
    funext a
    exact modelReplacement_eval P full m J J₀ (fun _ => op) w χ ζ q y a
  rw [hb]
  funext ⟨t,l⟩
  cases l with
  | inr b =>
    simp only [rawExpansion,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rfl
  | inl z =>
    let p := pick t
    let U := jointFactors idx p left z
    have hs : ∀ r : Fin k × β, r.2 ≠ (p r.1).1 → U r = 1 := by
      intro r hr
      simp [U,jointFactors,hr]
    symm
    refine (expandShift (RetainedBox full m J) (Subtype P) (fun a => (p a).1) U hs).trans ?_
    simp only [rawExpansion,List.map_map,List.map_ofFn,Function.comp_def]
    congr 2
    funext a
    simp [singleLetters,U,jointFactors,p]

#print axioms streamLetterExpansion
end Q484.SingleCrystal
