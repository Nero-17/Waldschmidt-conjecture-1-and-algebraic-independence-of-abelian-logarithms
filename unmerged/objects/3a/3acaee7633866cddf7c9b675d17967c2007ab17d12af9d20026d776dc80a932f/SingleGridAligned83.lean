import Q484.HeightFull.Rank61SingleGridJet
import Q484.HeightGrid.JetTransport
namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.Height.MarkedProjection Q484.FourierCut
noncomputable section
open scoped Classical
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
variable {I B F : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)] [AddCommGroup B] [Field F]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {d N : ℕ} [NeZero N] (e : Fin d ≃ Col I (PairIndex I))
    (β : killedBy N B ≃+ ZMod N × ZMod N) (coord : B → Fin 3 → F)
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
local notation "G" => Multiplicative (Fin d → ZMod N)


open Q484.Mixed Q484.Smooth Q484.Main Matrix MvPolynomial Q484.Criterion Q484.Readout
private theorem alignNonzero83 {Z : Type} (fn : ∀ z : ℂ, z ≠ 0 → Z)
    {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (eq : x = y) : fn x hx = fn y hy := by
  subst y
  rfl

theorem singleGridAligned83 {A : Type} [AddCommGroup A]
    {H : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, IsEmpty (H i)] (E : EllipticChart H)
    (β' : killedBy N B ≃+ ZMod N × ZMod N)
    (r : ZMod N ≃+ ZMod N)
    (σ : F →+* ℂ)

    (n : ℕ) (hn : n.Coprime N) (hpos : 0 < n) (hn' : σ (n:F) ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hdet : U.det = 2 * Real.pi * Complex.I)
    (expE : (ℂ × ℂ) →+ A) (ι : B →+ A)
    (period : ∀ v : ℤ × ℤ, ι (β'.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val =
      expE (Ω ((v.1:ℂ)/N,(v.2:ℂ)/N)))
    (L : Type) [Field L] [IsAlgClosed L] [Algebra L ℂ]
    {d₀ : ℕ} (idx : Fin d₀ ≃ SingleCol I (PairIndex I))
    (row col : PairIndex I → I) (g₂ : F) (hg : σ g₂ = E.g₂)
    (a : MarkIndex I (PairIndex I) → ℤ) {L₀ : ℕ} (x₀ : MarkParam I (PairIndex I) → Fin L₀)
    (q : MvPolynomial (ChosenGenerator I (PairIndex I)) F)
    (t : Multiplicative (Fin d₀ → ZMod N))
    (hc : ∀ v z u, v ≠ 0 → expE (z,u) = ι v →
      E.S z ≠ 0 ∧ ∀ j : Fin 3, σ (coord v j) = ![u - E.ζ z, E.X z, E.Y z] j) :
    let π := idx.symm ∘ collapseCol ∘ e
    let w := (t.toAdd ∘ idx.symm) ∘ collapseCol
    let w' := chosenBasisChange β β' r w
    (∀ i, chosenGeneratorBase β' w' i ≠ 0) →
    (∀ j, σ ((root ((columnSplit I N w).1.2.2 j)).val.toMul : F) =
      Complex.exp ((((columnSplit I N w').1.2.2 j).val : ℂ) *
        (2 * Real.pi * Complex.I / (N:ℂ)))) →
    let act := rank61SingleAct (I:=I) β β' r n hn
    let p := hpComplexCenter (Multiplicative.ofAdd (act (t.toAdd ∘ idx.symm) ∘ idx))
    let point := chosenGeneratorPoint e β coord (fun b => ((root b).val.toMul : F))
      (Multiplicative.ofAdd (t.toAdd ∘ π))
    let node := fun i => gridNode F (x₀ i)
    let h : (n:ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    let b := chosenGeneratorChart E e (RingHom.id ℂ) (n:ℂ) h Ω U hτ
    let M := markedIncrementMatrix row col (fullPoint a (some x₀)) (n:ℂ) h Ω U hτ
    let v := symbolDirections ((2 * Real.pi * Complex.I : ℂ) • ((singleMatrix M).submatrix idx idx)ᵀ)
    let W := fun (i : Fin d) (j : ChosenGenerator I (PairIndex I)) =>
      ∑ s, C (shearMatrix row col node s (e i)) * chosenGeneratorField (n:F) g₂ s j
    ∀ k : Fin d₀ → ℕ,
      σ (eval point (mixedJetPoly (rank61SingleFields π W) (fun _ : Unit => q) () k)) =
      holoMultiDeriv v k (fun y => eval (b (y ∘ π)) (MvPolynomial.map σ q)) p /
        (∏ j, ((k j).factorial : ℂ)) := by
  intro π w w' hnz hr act p point node h b M v W k
  have hnode : σ ∘ node = fullPoint a (some x₀) := by
    funext j
    exact map_natCast σ (x₀ j).val
  have hncast : σ (n:F) = (n:ℂ) := map_natCast σ n
  have hb : chosenGeneratorChart E e σ (n:F) hn' Ω U hτ = b := by
    change chosenGeneratorChart E e (RingHom.id ℂ) (σ (n:F)) hn' Ω U hτ = b
    exact alignNonzero83
      (fun z hz => chosenGeneratorChart E e (RingHom.id ℂ) z hz Ω U hτ) hn' h hncast
  have hM := alignNonzero83
    (fun z hz => markedIncrementMatrix row col (σ ∘ node) z hz Ω U hτ) hn' h hncast
  have hM' := congrArg (fun z => markedIncrementMatrix row col z (n:ℂ) h Ω U hτ) hnode
  refine Eq.trans (rank61SingleGridJet e β coord root E β' r σ n hn hpos hn'
    Ω U hτ hdet expE ι period L idx row col g₂ hg node q t hc hnz hr k) ?_
  have hv : symbolDirections (U.det • ((singleMatrix
      (markedIncrementMatrix row col (σ ∘ node) (σ (n:F)) hn' Ω U hτ)).submatrix idx idx)ᵀ) = v := by
    exact congrArg₂ (fun (s : ℂ) (B : Matrix (Col I (PairIndex I)) (Col I (PairIndex I)) ℂ) =>
      symbolDirections (s • ((singleMatrix B).submatrix idx idx)ᵀ)) hdet (hM.trans hM')
  exact congrArg₂ (fun (dir : Fin d₀ → Fin d₀ → ℂ)
      (chart : (Fin d → ℂ) → ChosenGenerator I (PairIndex I) → ℂ) =>
      holoMultiDeriv dir k (fun y => eval (chart (y ∘ π)) (MvPolynomial.map σ q)) p /
        (∏ j, ((k j).factorial : ℂ))) hv hb
#print axioms singleGridAligned83
end
end Q484.HeightGrid

