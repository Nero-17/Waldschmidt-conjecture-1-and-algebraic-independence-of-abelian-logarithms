import Q484.SignedFull.SingleLocalModel83
namespace Q484.CompareFull.Split
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open Q484.Arch Q484.Mixed Q484.ChartPhysical Q484.FourierCut Q484.Height Q484.Crystal MvPolynomial Matrix
open Q484.Height.MarkedProjection Q484.Main Filter
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency true
variable {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {H : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, Fintype (H i)] [∀ i, IsEmpty (H i)]
    {r d d₀ : ℕ}
local notation "J" => PairIndex I
set_option synthInstance.maxSize 8192
noncomputable section

theorem singlePaidLocal45
    {E : ℝ} {target : Option ℝ} {K Cside C : ℝ}
    (e : Fin d ≃ SingleCol I J) (idx : Fin d₀ ≃ Col I J) (row col : J → I)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (depth u v : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (hτ : U.det ≠ 0)
    (hU : ∀ w : ℂ × ℂ, U *ᵥ periodPair w = periodPair (U.det • Ω.symm w))
    (hdet : U.det = 2 * Real.pi * Complex.I)
    (P : FW.Periods) (ha : (Ω (1,0)).1 = P.a) (hb : (Ω (0,1)).1 = P.b)
    (curve : EllipticChart H) (simple : ∀ z, curve.S z = 0 → deriv curve.S z ≠ 0)
    (zeros : ∀ z, curve.S z = 0 → ∃ j, z = FW.period P j)
    (n : ℕ) (hn : 0 < n) (hd : 0 < d) (hr : 0 < r) (hu : 41 ≤ u) (hv : 154 ≤ v)
    (side : ((u+v+50:ℕ):ℝ) ≤ Cside) (cost : ((u+v+50:ℕ):ℝ) ≤ C)
    (loss : target.elim 2 (fun t => max (E+3) t + 4) ≤ (u:ℝ)) :
    ∃ power : ℕ, ∀ (seq : ℕ → ℕ), Tendsto seq atTop atTop → ∀ᶠ t in atTop,
    let m := seq t
    ∀ [NeZero (m^(2*r))] [Nonempty (Fin ⌈(X m)^3⌉₊)],
    ∀ (D : ℝ),
    let N := m^(2*r)
    let R := smoothR m
    let Y := Multiplicative (Fin d → ZMod N)
    let P₀ := (m:ℝ)*D^(2*exponent d (2*r))
    (m:ℝ) ≤ P₀ → P₀*R^(u+v+50) ≤ (m:ℝ)^2 → (2:ℝ)^30 * (2*d+2:ℕ) ≤ K →
    ∀ (L : ℕ) (_ : 1 ≤ L) (_ : L ≤ m^depth) (x : MarkParam I J → Fin L)
      {F : Type} [Field F] [NumberField F] (σ : F →ₐ[ℚ] ℂ)
      (σ₀ : F →+* ℂ) (ζ : F) (χ : Y → Y →* Fˣ)
      (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1)
      (hχ : Function.Injective χ) (hval : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
      {A B : Type} [AddCommGroup A] [AddCommGroup B]
      (β β' : killedBy N B ≃+ ZMod N × ZMod N) (coord : B → Fin 3 → F)
      (root : ZMod N ≃+ killedBy N (Additive Fˣ)) (rr : ZMod N ≃+ ZMod N)
      (cop : n.Coprime N) (expE : (ℂ × ℂ) →+ A) (ι : B →+ A)
      (period : ∀ w : ℤ × ℤ, ι (β'.symm ((w.1 : ZMod N),(w.2 : ZMod N))).val =
        expE (Ω ((w.1:ℂ)/N,(w.2:ℂ)/N)))
      (g₂ : F) (hg : σ g₂ = curve.g₂)
      (hc : ∀ b z t, b ≠ 0 → expE (z,t) = ι b →
        curve.S z ≠ 0 ∧ ∀ j : Fin 3, σ (coord b j) = ![t - curve.ζ z, curve.X z, curve.Y z] j)
      (chart : Finset Y) (_ : chart.card * ⌊R⌋₊^40 ≤ Fintype.card Y),
    (∀ t ∉ chart, let w := (t.toAdd ∘ e.symm) ∘ collapseCol
      let w' := chosenBasisChange β β' rr w
      (∀ i, chosenGeneratorBase β' w' i ≠ 0) ∧
      (∀ j, σ ((root ((columnSplit I N w).1.2.2 j)).val.toMul : F) =
        Complex.exp ((((columnSplit I N w').1.2.2 j).val : ℂ) * (2 * Real.pi * Complex.I / (N:ℂ))))) →
    let node := fun i => gridNode F (x i)
    let diagMap := e.symm ∘ collapseCol ∘ idx
    let point := fun t : Y => chosenGeneratorPoint idx β coord (fun b => ((root b).val.toMul : F))
      (Multiplicative.ofAdd (t.toAdd ∘ diagMap))
    let act := rank61SingleAct (I:=I) β β' rr n cop
    let hn₀ : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    let M := (2 * Real.pi * Complex.I : ℂ) •
      ((singleMatrix (markedIncrementMatrix row col (fullPoint a (some x)) (n:ℂ) hn₀ Ω U hτ)).submatrix e e)ᵀ
    let h₀ := fun j : Fin (2*r) → Fin d => eval node (coefficients row col r f a F (selectCol ∘ e ∘ j))
    ∀ q : (Fin (2*r) × Fin ⌈(X m)^3⌉₊) → BoundedFrequency d m →
        MvPolynomial (ChosenGenerator I J) (MvPolynomial (MarkParam I J) F),
    (∀ b w, let p := MvPolynomial.map σ.toRingHom (MvPolynomial.map (eval node) (q b w))
      (p.totalDegree:ℝ) ≤ P₀*R^u ∧ ∀ j, ‖p.coeff j‖ ≤ Real.exp (P₀*R^u)) →
    let left := fun b w => productJet (jetOrder m) (fun y : Y =>
      rank61SingleSymbolic idx e row col (chosenGeneratorField (n:F) g₂) (point y) (q b w))
    (∀ i, eval node (coefficients row col r f a F (selectCol ∘ e ∘ i)) = h₀ i) ∧
    LocalModel D E target power K Cside C (orbitGridUnit e act)
      (globalFullTransform (fun _ : Fin (2*r) => M) (fun j => σ (eval node (coefficients row col r f a F (selectCol ∘ e ∘ j))))) σ.toRingHom divisionQ (fun _ => χ) h₀ ζ
      (fun b w => (left b w).map (eval node)) := by
  obtain ⟨power, run⟩ := rank83SingleLocalModel (E:=E) (target:=target) (K:=K)
    (Cside:=Cside) (C:=C) (r:=r) e idx row col f a depth u v U Ω hτ hU hdet P ha hb
    curve simple zeros n hn hd hr hu hv side cost loss
  refine ⟨power, ?_⟩
  intro seq hs
  filter_upwards [hs.eventually run] with t ht
  intro m nz ne D N R Y P₀ hP hsize hK L hl hL x F _ _ σ σ₀ ζ χ hζ hroot hχ hval A B _ _ β β' coord
    root rr cop expE ι period g₂ hg hc chart hcard good node diagMap point act hn₀ M h₀ q hq left
  refine ⟨fun _ => rfl, ?_⟩
  exact ht D hP hsize hK L hl hL x σ σ₀ ζ χ hζ hroot hχ hval β β' coord root rr cop expE ι period g₂ hg hc chart hcard good q hq
#print axioms singlePaidLocal45
end
end Q484.CompareFull.Split
