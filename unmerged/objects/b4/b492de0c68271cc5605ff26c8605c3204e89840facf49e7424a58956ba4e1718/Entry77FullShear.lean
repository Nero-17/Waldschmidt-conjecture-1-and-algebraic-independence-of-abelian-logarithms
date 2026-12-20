import Q484.Katz.Entry77FullReceive
import Q484.Katz.Entry77GridIncoming
open Q484.Upper Q484.Stopping Q484.Height.MarkedProjection Q484.HeightFull Q484.Height.ComplexFactor 
open Q484.Height Q484.Signed
namespace Q484.Katz
open Q484.Division NumberField IsDedekindDomain Q484.CrystalFull Q484.Crystal Q484.Readout
open Q484.JointCrystal Q484.Criterion Q484.HeightGrid MvPolynomial Q484.CompareFull
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext Q484.Tensor
open scoped Classical
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option Elab.async false

open Q484.Mixed Q484.Local Q484.Spectral Q484.MovingCompare
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open scoped Q484.Signed.Direct
attribute [local instance] primeFact weierstrassAction
def Entry77FullShear {d : ℕ} {F K : Type} [Field F] [NumberField F] [NormedField K]
    [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [Algebra F K]
    (E₀ E₁ : WeierstrassCurve F) (Bp : Matrix (Fin 2) (Fin 2) K)
    (index : Fin d ≃ Letter Unit) (fixedCols : Fin 2 → F)
    (a : Fin (d+1) → Q484.Height.MarkedProjection.Frame Entry77Labels F)
    (ℓ : ℕ) [hlp : Fact ℓ.Prime] (hπ : ‖(ℓ:K)‖ = (ℓ:ℝ)⁻¹) : Prop :=
    letI := markedPlace_isMaximal (algebraMap F K) hlp.out hπ
    letI := markedPlace_liesOver (algebraMap F K) hlp.out hπ
    ∃ C T : ℝ, 1 ≤ C ∧ 0 ≤ T ∧
    ∀ (n : ℕ) [NeZero n], 2 ≤ n → ¬ ℓ ∣ n →
    ∀ (r : ℕ) [Fintype (BoundedFrequency (d+1) r)]
      (source : BoundedFrequency (d+1) r → MvPolynomial Entry77Vars F) (J₀ Dmax bits : ℕ)
      (P height : ℝ) (τ : F →+* ℂ) (imag : F), τ imag = Complex.I →
    0 ≤ P → 0 ≤ height →
    (∀ j, (source j).totalDegree ≤ Dmax) →
    (∀ j m, ∃ a b : ℤ, (2:F)^bits * (source j).coeff m = (a:F) + (b:F)*imag) →
    (∀ (ψ : F →+* ℂ) j m, ‖ψ ((source j).coeff m)‖ ≤ Real.exp height) →
    ∃ H : ℕ, (H:ℝ) ≤ C*(1+P+bits+J₀+Dmax) ∧
    ∀ [Algebra F ℂ] (Ω : Type) [Field Ω] [Algebra F Ω] [DecidableEq Ω]
      [Algebra Ω ℂ] [IsScalarTower F Ω ℂ] [IsGalois F Ω]
      (betti : ∀ i : Option Unit, CurveBetti (markedShort ((i.elim E₀ (fun _ => E₁)).c₄/12)
        ((i.elim E₀ (fun _ => E₁)).c₆/216)) Ω)
      (M : IntermediateField F Ω) [Normal F M] [NumberField M] [DecidableEq M]
      (ρ' : (M ≃ₐ[F] M) →* CoordinateAut (Q484.CrystalFull.Letter Unit) n)
      (decode : ∀ (g : Ω ≃ₐ[F] Ω) x i t, manyNodeDecode betti n (ρ' (g.restrictNormal M) x) i t =
        torsionTranslate n g (manyNodeDecode betti n x i t)),
    ∃ (lift : ∀ v, receiveField M ℓ (markedPlace (algebraMap F K)) v →+* K),
      (∀ v x, ‖lift v x‖ = ‖x‖) ∧
      (∀ v a, lift v (algebraMap M _ (algebraMap F M a)) = algebraMap F K a) ∧
    ∃ (Tv : ∀ v, Matrix (Fin 2) (Fin 2) (receiveField M ℓ (markedPlace (algebraMap F K)) v)),
      (∀ v, (Tv v).map (lift v) = Bp) ∧
    ∀ (v : Multiplicative (Fin (d+1) → ZMod n) → Values (F:=M) Entry77Labels)
    (ok : Multiplicative (Fin (d+1) → ZMod n) → Prop)
    (valid : ∀ x : Multiplicative (Fin (d+1) → ZMod n), x.toAdd ∉ entry77GridSmall index n → ok x) (Y : ∀ i, Entry77Labels i → F)
    (a₀ : Entry77GridReadout F M E₀) (a₁ : Entry77GridReadout F M E₁)
    (grid₁ : ∀ x : Multiplicative (Fin (d+1) → ZMod n), x.toAdd ∉ entry77GridSmall index n →
      GridManyValues (algebraMap M ℂ) (v x) (periodForms (manyPairIndex index) (manyPairPeriod index a₀.frame (fun _ => a₁.frame))
        (fun _ => false)) (entry77GridReadoutCharts a₀ a₁) (entry77GridArg x))
    (B' z : ℕ) (hB' : 1 ≤ B') (hz : 0 < z)
    (hx : ∀ (σ : M →+* ℂ) y, ‖σ (v y).X‖ ≤ (B':ℝ))
    (hw : ∀ (σ : M →+* ℂ) y i, ‖σ ((v y).W i)‖ ≤ (B':ℝ))
    (hw' : ∀ (σ : M →+* ℂ) y i, ‖σ ((v y).W' i)‖ ≤ (B':ℝ))
    (hb : ∀ (σ : M →+* ℂ) y i, ‖σ ((v y).B i)‖ ≤ (B':ℝ))
    (hxI : ∀ y, IsIntegral ℤ ((z:M)*(v y).X))
    (hwI : ∀ y i, IsIntegral ℤ ((z:M)*(v y).W i))
    (hw'I : ∀ y i, IsIntegral ℤ ((z:M)*(v y).W' i))
    (hbI : ∀ y i, IsIntegral ℤ ((z:M)*(v y).B i)),
    let S := ↥(primesOverFinset (markedPlace (algebraMap F K)) (𝓞 M))
    ∃ (poly : BoundedFrequency (d+1) r → Multiplicative (Fin (d+1) → ZMod n) → (Fin (d+1) → ℕ) →
        MvPolynomial (Fin 2 × Fin 2) M) (archT costT : ℝ),
    costT ≤
      T*(1+(bits:ℝ)+height+(H:ℝ)+Dmax+J₀)*
        (1+Real.log (2+(H:ℝ)+Dmax+J₀)+Real.log z+Real.log B') ∧
    0 ≤ archT ∧
    (∀ u y k, (∑ i,k i) ≤ J₀ → (poly u y k).totalDegree ≤ J₀) ∧
    (∀ (τ : M →+* ℂ) u y k, (∑ i,k i) ≤ J₀ → ∀ m, ‖τ ((poly u y k).coeff m)‖ ≤ archT) ∧
    jointEnvelope (fun x => ∃ u y k, (∑ i,k i) ≤ J₀ ∧ ∃ m, (poly u y k).coeff m = x)
      costT ∧
    ∀ (R : ℝ) (c' : ℕ), 2 ≤ R → 4 ≤ n → R^62 ≤ (n:ℝ) → (c':ℝ) ≤ R →
    ∃ shift : S → Equiv.Perm (Multiplicative (Fin (d+1) → ZMod n)),
    ∃ small : S → BoundedFrequency (d+1) r → Finset (Multiplicative (Fin (d+1) → ZMod n)),
      (∀ s u, ((small s u).card : ℝ)*R^62 +
        (Fintype.card (Multiplicative (Fin (d+1) → ZMod n)) : ℝ)*c' ≤
        (Fintype.card (Multiplicative (Fin (d+1) → ZMod n)) : ℝ)*R^31) ∧
    let pt := fun v => entry77Pt (Tv v)
    let G := Multiplicative (Fin (d+1) → ZMod n)
    let a' := fun u x k => jetAtPoint (denom Entry77Labels)
      (fun i => frameManyW (entry77GridG₂ fixedCols E₁) Y (a i)) source (point (ok x) (v x)) u k
    let d := d+1
    let c := c'
    let prec := P
    let degree := J₀
    let a := a'
    ∀ {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)] [IsEmpty I] [IsEmpty J]
      (q : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ) (anchor : MarkIndex I J ⊕ Fin 5 → ℕ) {D₁ c₁ : ℕ} {C₁ : ℝ} (control : Entry77TrimControl q anchor D₁ c₁ C₁) {m : ℕ} (h : ∀ i, anchor i < m),
    let y : Node I J m := fun i => ⟨anchor i,h i⟩
  
      ∀ {β : Type} [Fintype β] [DecidableEq β]
      (idx : Fin d → Col I J)
      (P : (↥(allSelections (Fin (2 * degreeBound q)) (β × Fin d)) → ZMod n) → Prop)
      [Fintype (Subtype P)] [DecidableEq (Subtype P)]
      (full : Finset (↥((fullSelectionIndices (Fin (2 * degreeBound q)) (β × Fin d))ᶜ) ⊕ (Fin (2 * degreeBound q) → β))) (J₁ : ℕ)
      [Nonempty (JetIndex d J₀)]
      (χ : (Fin (2 * degreeBound q) × β) → G → G →* Mˣ) (ζ : M) (freq : (Fin (2 * degreeBound q) × β) → G → Fin d → ZMod n)
      (fw : complexBallApproximation M)
      (costU recv arch : ℝ)
      (data : jetRowCosts ℓ (markedPlace (algebraMap F K)) J₀ (fun (u : BoundedFrequency d r) (x : G) (j : Fin d → ℕ) (_ : Unit) => a u x j) R c costU recv arch)
      (hv : 0 ≤ recv) (Mprice : ℝ) (hM : 0 ≤ Mprice)
      (hsize : recv ≤ Mprice)
      (hχ : ∀ t, Function.Injective (χ t)) (hζ : ζ ^ n = 1) (ha : ¬ ℓ ∣ Fintype.card G)
      (price : (2:ℝ)^(Real.logb 2 ℓ * ((J₁ + full.card * (r-1) : ℕ) : ℝ)) ≤ (2:ℝ)^Mprice),


    let σ := fun v : ↥(primesOverFinset (markedPlace (algebraMap F K)) (𝓞 M)) => algebraMap M (receiveField M ℓ (markedPlace (algebraMap F K)) v)
    let raw := fun u => productJet J₀ (a u)
    let op := fun v u => waveShear (productPerm d J₀ (shift v)) (productJet J₀ (fun y j => rename entry77Idx (poly u y j)))
    let e := ⌈Mprice / (Real.log ℓ / Real.log 2)⌉₊
    let precisionExponent := 2 * e + ⌈40 * prec / (Real.log ℓ / Real.log 2)⌉₊ + 1
    let T₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) M := 1
    let corr := fun v => waveShear (productPerm d J₀ (shift v)) T₀
    let archU := (2:ℝ)^arch
    let archLift := (Fintype.card (JetIndex d J₀ × G) : ℝ) * (Real.exp (ballThreshold M) * (ℓ:ℝ)^precisionExponent / (ℓ:ℝ)^e)^2
    let costLift := 2 * (e:ℝ) * Real.log ℓ + Real.log (max 1 archLift)
    let H := (2:ℝ)^Mprice
    let ε := (2:ℝ)^(-40*prec)
    let h₀ := fun i : Fin (2 * degreeBound q) → Fin d => pureCoordinates _ (Q484.JointCrystal.jetDirection I J M) (idx ∘ i)
    let w := fun i : Fin (2 * degreeBound q) → Fin d => MvPolynomial.map (algebraMap ℚ M) (entry77FullPoly entry77Idx q
      (fiveShears (fun i => ((y (.inr i)).val : ℚ))) (idx ∘ i))
    let right := jetRight χ freq full J₁ J₀ (movingDirection β h₀) ζ P r
    ∀ target : Prop, (∀ (except : ↥(primesOverFinset (markedPlace (algebraMap F K)) (𝓞 M)) → BoundedFrequency d r → Finset G)
      (deleted : ℕ), (∀ v u, small v u ⊆ except v u) →
      (∀ v u, Fintype.card (JetIndex d J₀) * (except v u).card ≤ deleted) →
      (deleted : ℝ)*R^31 ≤ Fintype.card (JetIndex d J₀ × G) →
    let mask := fun v u => (Finset.univ (α := JetIndex d J₀)) ×ˢ except v u
    ∀ (U : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) M) (correction : ↥(primesOverFinset (markedPlace (algebraMap F K)) (𝓞 M)) → BoundedFrequency d r → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) M),
    let repl : ↥(primesOverFinset (markedPlace (algebraMap F K)) (𝓞 M)) → BoundedFrequency d r → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial (MarkParam (Fin 2) Empty) M) := fun v u => eraseRows (mask v u) (op v u) * (corr v).map (MvPolynomial.C : M →+* MvPolynomial (MarkParam (Fin 2) Empty) M) + (correction v u).map MvPolynomial.C
    let family : M → Prop := fun z => ∃ v u i j m₀, (repl v u i j).coeff m₀ = z
    (∀ v u i j, (op v u i j).totalDegree ≤ degree) ∧
    (∀ v u i j, (repl v u i j).totalDegree ≤ degree) ∧
    (∀ v u i j, ∃ t : 𝓞 M, ((ℓ^(2*e):ℕ):M) * correction v u i j = algebraMap (𝓞 M) M t) ∧
    ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card (JetIndex d J₀ × G) : ℝ) * (2 * (c:ℝ)) ∧
    (∀ v u, (correction v u).rank ≤ deleted + (1 - U).rank + (1 - T₀).rank) ∧
    (∀ v u, ((correction v u).rank : ℝ) * R^31 ≤ (deleted:ℝ) * R^31 + (Fintype.card (JetIndex d J₀ × G) : ℝ) * (2 * (c:ℝ) + 2 * (0:ℝ))) ∧
    (∀ (τ : M →+* ℂ) u i j, ‖τ ((raw u * U) i j)‖ ≤ archU) ∧
    (∀ v (τ : M →+* ℂ) u i j m₀, ‖τ ((repl v u i j).coeff m₀)‖ ≤ archT + archLift) ∧
    jointEnvelope family (costT + costLift + Real.log 2) ∧
    jointEnvelope (fun z => (∃ u i j, (raw u * U) i j = z) ∨ family z)
      (costU + (costT + costLift + Real.log 2)) ∧

    jointEnvelope (fun z => ∃ u i j, (raw u * U) i j = z) costU →
    let left := fun (v : ↥(primesOverFinset (markedPlace (algebraMap F K)) (𝓞 M))) (_ : Fin (2 * degreeBound q) × β) => repl v
    let left₀ := fun (_ : Fin (2 * degreeBound q) × β) (u : BoundedFrequency d r) => raw u * U
    let rawLetters := singleLetters (RetainedBox full r J₁) (Subtype P) left₀ right
    let source := fun v => modelReplacement P full r J₁ J₀ (left v) w χ ζ freq
    let replLetters := fun v l => (source v l).map (entry77Subst entry77ShearIdx)
    ∀ (sample : ∀ v, Entry77V → receiveField M ℓ (markedPlace (algebraMap F K)) v),
    (∀ v (ℓ₀ : MvPolynomial Entry77V M), MvPolynomial.eval (sample v) (MvPolynomial.map (σ v) (entry77Subst entry77ShearIdx ℓ₀)) =
      MvPolynomial.eval (pt v) (MvPolynomial.map (σ v) ℓ₀)) →
    (      ∃ E : Ideal (𝓞 M), E ≠ ⊥ ∧ normalizedLogNorm E ≤ (costT + costLift + Real.log 2) ∧
      let B := (Fintype.card (JetIndex d J₀ × G):ℝ) *
        (((degree:ℝ)+1)^Fintype.card (MarkParam (Fin 2) Empty) * (archT + archLift))
      let T := J₁ + full.card * (r-1)
      let n := Fintype.card (Fin (2 * degreeBound q) × β → G) * c₁ ^ T * T.factorial
      let den := E * Ideal.span {(n : 𝓞 M)}
      let finalDegree := max degree (T*D₁)
      let b := max 1 (C₁ * ((finalDegree+1:ℕ):ℝ)^D₁)
      let right := (1 + Fintype.card ↥(allSelections (Fin (2 * degreeBound q)) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin (2 * degreeBound q)) (β × Fin d))ᶜ) ⊕ (Fin (2 * degreeBound q) → β)) : ℝ) *
          b * (1 + J₀ : ℝ)^Fintype.card (Fin (2 * degreeBound q) × β)) ^ T
      let Y := Subtype P × ((RetainedBox full r J₁ × (Fin (2 * degreeBound q) × β → G)) × (Fin (2 * degreeBound q) × β → JetIndex d J₀))
      den ≠ ⊥ ∧ normalizedLogNorm den ≤ (costT + costLift + Real.log 2) + Real.log (n:ℝ) ∧
      (∀ v l a b, (replLetters v l a b).totalDegree ≤ 5*finalDegree) ∧
      (∀ v l a b, gridIdealClear den (replLetters v l a b)) ∧
      ∀ v (σ : M →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass σ 1 (replLetters v l i j) ≤
        32^finalDegree * (Fintype.card Y * (gridMassFactor (MarkParam (Fin 2) Empty) finalDegree *
          max (B * ((finalDegree+1:ℕ):ℝ)^degree) right))) →
    (∀ v l a b, ‖algebraMap M (receiveField M ℓ (markedPlace (algebraMap F K)) v) (rawLetters l a b)‖ ≤ H) ∧
    (receivingJet q 0 Bp 0 0 y = pureCoordinates _ (Q484.JointCrystal.jetDirection I J K) →
    ∀ v l a b, localPair H ε (algebraMap M (receiveField M ℓ (markedPlace (algebraMap F K)) v) (rawLetters l a b))
      (MvPolynomial.eval (sample v) (MvPolynomial.map (algebraMap M (receiveField M ℓ (markedPlace (algebraMap F K)) v)) (replLetters v l a b)))) → target) → target

theorem entry77FullShear {d : ℕ} {F K : Type} [Field F] [NumberField F] [NormedField K]
    [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [Algebra F K]
    (E₀ E₁ : WeierstrassCurve F) [E₀.IsElliptic] [E₁.IsElliptic] (Bp : Matrix (Fin 2) (Fin 2) K)
    (index : Fin d ≃ Letter Unit) (fixedCols : Fin 2 → F)
    (a : Fin (d+1) → Q484.Height.MarkedProjection.Frame Entry77Labels F)
    [IsAlgClosed K] (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
    (ℓ : ℕ) [hlp : Fact ℓ.Prime] (hπ : ‖(ℓ:K)‖ = (ℓ:ℝ)⁻¹)
    (good : ‖algebraMap F K E₀.Δ‖ = 1)
    (ξ₀ : Fin 2 → Fin (d+1) → Fin 2 → K)
    (hξ : ∀ i j, ξ₀ i j = ![algebraMap F K ((a j).z (some (),i)),algebraMap F K ((a j).t (some (),i))])
    (frames : Entry77Frames (σ:=Fin (d+1)) ‖ξ₀‖ E₀ (fun _ : Unit => E₁) (fun _ => Bp)) (hdet : Bp.det = 1) :
    Entry77FullShear E₀ E₁ Bp index fixedCols a ℓ hπ := by
  letI := markedPlace_isMaximal (algebraMap F K) hlp.out hπ
  letI := markedPlace_liesOver (algebraMap F K) hlp.out hπ
  obtain ⟨C,T,hC,hT,run⟩ :=
    entry77FullReceive E₀ E₁ Bp index fixedCols a lattice uniform ℓ hπ good ξ₀ hξ frames
  obtain ⟨_,_,_,_,_,_,_,shear⟩ := frames.sheared ℓ (norm_nonneg _) hdet hπ
  refine ⟨C,T,hC,hT,?_⟩
  intro n _ hn prime r _ source J₀ Dmax bits P height τ imag hi hP ht hdeg hden hall
  obtain ⟨H,bh,get⟩ := run n hn prime _ source J₀ Dmax bits P height τ imag hi hP ht hdeg hden hall
  refine ⟨H,bh,?_⟩
  intro iF Ω _ _ _ _ _ _ betti M _ _ dm ρ' decode
  obtain ⟨lift,iso,compat,Tv,hTv,applyShear⟩ := shear M
  refine ⟨lift,iso,compat,Tv,hTv,?_⟩
  intro v ok valid Y a₀ a₁ grid₁ B' z hB' hz hx hw hw' hbx hxI hwI hw'I hbI S
  obtain ⟨poly,archT,costT,priceT,haT,degreeT,coeffT,envelopeT,perm⟩ :=
    get Ω betti M ρ' decode lift compat v ok valid Y a₀ a₁ grid₁
      B' z hB' hz hx hw hw' hbx hxI hwI hw'I hbI
  refine ⟨poly,archT,costT,priceT,haT,degreeT,coeffT,envelopeT,?_⟩
  intro R c' hR hn' hscale hc
  obtain ⟨shift,small,budget,approx⟩ := perm R c' hR hn' hscale hc
  refine ⟨shift,small,budget,?_⟩
  intro pt G a' d' c prec degree a'' I J _ _ _ _ q anchor D₁ c₁ C₁ control m h y
  intro β _ _ idx P' _ _ full J₁ _ χ ζ freq fw costU recv arch data hv Mprice hM hsize hχ hζ ha price
  exact applyShear q anchor control h idx P' full r J₁ J₀ χ ζ freq fw R (by linarith) c' costU recv arch
    a' data poly hv P Mprice hP hM hsize hχ hζ ha price shift small budget approx J₀ archT costT
    haT degreeT coeffT envelopeT
#print axioms entry77FullShear
end Q484.Katz
