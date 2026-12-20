import Q484.Katz.Entry77FramesPhysical
import Q484.Katz.Entry77SubstLocal
import Q484.Katz.Entry77ShearBounds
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
theorem Entry77Frames.sheared {σ F K : Type} [Field F] [NumberField F] [NormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K] [Algebra F K] [Fintype σ]
    [IsAlgClosed K] (p : ℕ) [hp : Fact p.Prime]
    {E₀ E : WeierstrassCurve F} {N : ℝ} {B : Matrix (Fin 2) (Fin 2) K}
    (frames : Entry77Frames (σ:=σ) N E₀ (fun _ : Unit => E) (fun _ => B))
    (hn : 0 ≤ N) (hb : B.det = 1)
    (hπ : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    letI := markedPlace_isMaximal (algebraMap F K) hp.out hπ
    letI := markedPlace_liesOver (algebraMap F K) hp.out hπ
    ∃ (A : ℕ → Matrix (Fin 2) (Fin 2) F) (C : ℝ),
      (∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, let den := d^n * (n.factorial*d^n*1)
        0 < den ∧ Real.log den ≤ n * Real.log ((n:ℝ)+2) +
          (Real.log d + Real.log d) * ((n:ℝ)+n) ∧
        ∀ j k, IsIntegral ℤ ((den:F)*A n j k) ∧
          ∀ v : FinitePlace F, v ((den:F)*A n j k) ≤ 1) ∧
      (∃ H : ℝ, 0 ≤ H ∧ ∀ (ψ : F →+* ℂ) (n : ℕ) j k,
        Real.log (max 1 ‖ψ (A n j k)‖) ≤ H*n) ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop, ∀ j k,
        ‖B⁻¹ j k - algebraMap F K (A n j k)‖ ≤ δ) ∧
      0 < C ∧
      (∀ P M : ℝ, 0 ≤ P → 0 ≤ M → ∀ n : ℕ, ⌈C*(1+P+M)⌉₊ ≤ n →
      (∀ i j, ‖B⁻¹ i j - algebraMap F K (A (n+1) i j)‖ ≤ (2:ℝ)^(-40*P-M)) ∧
      ∀ (I J : Type) (k : ℕ) (w : Fin k → Col I J),
        ‖pureCoordinates k (Q484.JointCrystal.jetDirection I J K) w -
          pureCoordinates k (entry77PureCut I J B ((A (n+1)).map (algebraMap F K))) w‖ ≤
            (2:ℝ)^(-40*P-M)) ∧
    ∀ (L : Type) [Field L] [NumberField L] [Algebra F L],

    ∃ (lift : ∀ v, receiveField L p (markedPlace (algebraMap F K)) v →+* K),
      (∀ v x, ‖lift v x‖ = ‖x‖) ∧
      (∀ v a, lift v (algebraMap L _ (algebraMap F L a)) = algebraMap F K a) ∧
    ∃ (T : ∀ v, Matrix (Fin 2) (Fin 2) (receiveField L p (markedPlace (algebraMap F K)) v)),
      (∀ v, (T v).map (lift v) = B) ∧
    let pt := fun v => entry77Pt (T v)
    ∀ {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)] [IsEmpty I] [IsEmpty J]
      (q : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ) (anchor : MarkIndex I J ⊕ Fin 5 → ℕ) {D₁ c₁ : ℕ} {C₁ : ℝ} (control : Entry77TrimControl q anchor D₁ c₁ C₁) {m : ℕ} (h : ∀ i, anchor i < m),
    let y : Node I J m := fun i => ⟨anchor i,h i⟩
  
      ∀ {d N' : ℕ} [NeZero N'] {β G : Type} [Fintype β] [DecidableEq β]
      [Group G] [AddCommGroup G] [Fintype G] [DecidableEq G]
      (idx : Fin d → Col I J)
      (P : (↥(allSelections (Fin (2 * degreeBound q)) (β × Fin d)) → ZMod N') → Prop)
      [Fintype (Subtype P)] [DecidableEq (Subtype P)]
      (full : Finset (↥((fullSelectionIndices (Fin (2 * degreeBound q)) (β × Fin d))ᶜ) ⊕ (Fin (2 * degreeBound q) → β))) (r J₁ J₀ : ℕ)
      [Nonempty (JetIndex d J₀)] [Fintype (BoundedFrequency d r)]
      (χ : (Fin (2 * degreeBound q) × β) → G → G →* Lˣ) (ζ : L) (freq : (Fin (2 * degreeBound q) × β) → G → Fin d → ZMod N')
      (fw : complexBallApproximation L)
      (R : ℝ) (hr : 0 < R) (c : ℕ) (costU recv arch : ℝ)
      (a : BoundedFrequency d r → G → (Fin d → ℕ) → L)
      (data : jetRowCosts p (markedPlace (algebraMap F K)) J₀ (fun (u : BoundedFrequency d r) (x : G) (j : Fin d → ℕ) (_ : Unit) => a u x j) R c costU recv arch)
      (poly : BoundedFrequency d r → G → (Fin d → ℕ) → MvPolynomial (Fin 2 × Fin 2) L)
      (hv : 0 ≤ recv) (prec M : ℝ) (hP : 0 ≤ prec) (hM : 0 ≤ M)
      (hsize : recv ≤ M)
      (hχ : ∀ t, Function.Injective (χ t)) (hζ : ζ ^ N' = 1) (ha : ¬ p ∣ Fintype.card G)
      (price : (2:ℝ)^(Real.logb 2 p * ((J₁ + full.card * (r-1) : ℕ) : ℝ)) ≤ (2:ℝ)^M),


    let σ := fun v : ↥(primesOverFinset (markedPlace (algebraMap F K)) (𝓞 L)) => algebraMap L (receiveField L p (markedPlace (algebraMap F K)) v)
    let raw := fun u => productJet J₀ (a u)
    ∀ (shift : ↥(primesOverFinset (markedPlace (algebraMap F K)) (𝓞 L)) → Equiv.Perm G) (small : ↥(primesOverFinset (markedPlace (algebraMap F K)) (𝓞 L)) → BoundedFrequency d r → Finset G),
    let op := fun v u => waveShear (productPerm d J₀ (shift v)) (productJet J₀ (fun y j => rename entry77Idx (poly u y j)))
    let e := ⌈M / (Real.log p / Real.log 2)⌉₊
    let precisionExponent := 2 * e + ⌈40 * prec / (Real.log p / Real.log 2)⌉₊ + 1
    (∀ v u, ((small v u).card : ℝ) * R^62 + (Fintype.card G : ℝ)*c ≤ (Fintype.card G : ℝ)*R^31) →
    (∀ v u y, y ∉ small v u → ∀ j, (∑ t, j t) ≤ J₀ →
      ‖lift v (σ v (a u y j)) - eval₂Hom ((lift v).comp (σ v)) (fun ij : Fin 2 × Fin 2 => B ij.1 ij.2)
        (poly u (shift v y) j)‖ ≤ (2:ℝ)^(-40*prec)) →
    ∀ (degree : ℕ) (archT costT : ℝ), 0 ≤ archT →
    (∀ u y j, (∑ t, j t) ≤ J₀ → (poly u y j).totalDegree ≤ degree) →
    (∀ (τ : L →+* ℂ) u y j, (∑ t, j t) ≤ J₀ → ∀ m₀, ‖τ ((poly u y j).coeff m₀)‖ ≤ archT) →
    jointEnvelope (fun z => ∃ u y j, (∑ t, j t) ≤ J₀ ∧ ∃ m₀,
      (poly u y j).coeff m₀ = z) costT →
    let T₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) L := 1
    let corr := fun v => waveShear (productPerm d J₀ (shift v)) T₀
    let archU := (2:ℝ)^arch
    let archLift := (Fintype.card (JetIndex d J₀ × G) : ℝ) * (Real.exp (ballThreshold L) * (p:ℝ)^precisionExponent / (p:ℝ)^e)^2
    let costLift := 2 * (e:ℝ) * Real.log p + Real.log (max 1 archLift)
    let H := (2:ℝ)^M
    let ε := (2:ℝ)^(-40*prec)
    let h₀ := fun i : Fin (2 * degreeBound q) → Fin d => pureCoordinates _ (Q484.JointCrystal.jetDirection I J L) (idx ∘ i)
    let w := fun i : Fin (2 * degreeBound q) → Fin d => MvPolynomial.map (algebraMap ℚ L) (entry77FullPoly entry77Idx q
      (fiveShears (fun i => ((y (.inr i)).val : ℚ))) (idx ∘ i))
    let right := jetRight χ freq full J₁ J₀ (movingDirection β h₀) ζ P r
    ∀ target : Prop, (∀ (except : ↥(primesOverFinset (markedPlace (algebraMap F K)) (𝓞 L)) → BoundedFrequency d r → Finset G)
      (deleted : ℕ), (∀ v u, small v u ⊆ except v u) →
      (∀ v u, Fintype.card (JetIndex d J₀) * (except v u).card ≤ deleted) →
      (deleted : ℝ)*R^31 ≤ Fintype.card (JetIndex d J₀ × G) →
    let mask := fun v u => (Finset.univ (α := JetIndex d J₀)) ×ˢ except v u
    ∀ (U : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) L) (correction : ↥(primesOverFinset (markedPlace (algebraMap F K)) (𝓞 L)) → BoundedFrequency d r → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) L),
    let repl : ↥(primesOverFinset (markedPlace (algebraMap F K)) (𝓞 L)) → BoundedFrequency d r → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial (MarkParam (Fin 2) Empty) L) := fun v u => eraseRows (mask v u) (op v u) * (corr v).map (MvPolynomial.C : L →+* MvPolynomial (MarkParam (Fin 2) Empty) L) + (correction v u).map MvPolynomial.C
    let family : L → Prop := fun z => ∃ v u i j m₀, (repl v u i j).coeff m₀ = z
    (∀ v u i j, (op v u i j).totalDegree ≤ degree) ∧
    (∀ v u i j, (repl v u i j).totalDegree ≤ degree) ∧
    (∀ v u i j, ∃ t : 𝓞 L, ((p^(2*e):ℕ):L) * correction v u i j = algebraMap (𝓞 L) L t) ∧
    ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card (JetIndex d J₀ × G) : ℝ) * (2 * (c:ℝ)) ∧
    (∀ v u, (correction v u).rank ≤ deleted + (1 - U).rank + (1 - T₀).rank) ∧
    (∀ v u, ((correction v u).rank : ℝ) * R^31 ≤ (deleted:ℝ) * R^31 + (Fintype.card (JetIndex d J₀ × G) : ℝ) * (2 * (c:ℝ) + 2 * (0:ℝ))) ∧
    (∀ (τ : L →+* ℂ) u i j, ‖τ ((raw u * U) i j)‖ ≤ archU) ∧
    (∀ v (τ : L →+* ℂ) u i j m₀, ‖τ ((repl v u i j).coeff m₀)‖ ≤ archT + archLift) ∧
    jointEnvelope family (costT + costLift + Real.log 2) ∧
    jointEnvelope (fun z => (∃ u i j, (raw u * U) i j = z) ∨ family z)
      (costU + (costT + costLift + Real.log 2)) ∧

    jointEnvelope (fun z => ∃ u i j, (raw u * U) i j = z) costU →
    let left := fun (v : ↥(primesOverFinset (markedPlace (algebraMap F K)) (𝓞 L))) (_ : Fin (2 * degreeBound q) × β) => repl v
    let left₀ := fun (_ : Fin (2 * degreeBound q) × β) (u : BoundedFrequency d r) => raw u * U
    let rawLetters := singleLetters (RetainedBox full r J₁) (Subtype P) left₀ right
    let source := fun v => modelReplacement P full r J₁ J₀ (left v) w χ ζ freq
    let replLetters := fun v l => (source v l).map (entry77Subst entry77ShearIdx)
    ∀ (sample : ∀ v, Entry77V → receiveField L p (markedPlace (algebraMap F K)) v),
    (∀ v (p₀ : MvPolynomial Entry77V L), MvPolynomial.eval (sample v) (MvPolynomial.map (σ v) (entry77Subst entry77ShearIdx p₀)) =
      MvPolynomial.eval (pt v) (MvPolynomial.map (σ v) p₀)) →
    (      ∃ E : Ideal (𝓞 L), E ≠ ⊥ ∧ normalizedLogNorm E ≤ (costT + costLift + Real.log 2) ∧
      let B := (Fintype.card (JetIndex d J₀ × G):ℝ) *
        (((degree:ℝ)+1)^Fintype.card (MarkParam (Fin 2) Empty) * (archT + archLift))
      let T := J₁ + full.card * (r-1)
      let n := Fintype.card (Fin (2 * degreeBound q) × β → G) * c₁ ^ T * T.factorial
      let den := E * Ideal.span {(n : 𝓞 L)}
      let finalDegree := max degree (T*D₁)
      let b := max 1 (C₁ * ((finalDegree+1:ℕ):ℝ)^D₁)
      let right := (1 + Fintype.card ↥(allSelections (Fin (2 * degreeBound q)) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin (2 * degreeBound q)) (β × Fin d))ᶜ) ⊕ (Fin (2 * degreeBound q) → β)) : ℝ) *
          b * (1 + J₀ : ℝ)^Fintype.card (Fin (2 * degreeBound q) × β)) ^ T
      let Y := Subtype P × ((RetainedBox full r J₁ × (Fin (2 * degreeBound q) × β → G)) × (Fin (2 * degreeBound q) × β → JetIndex d J₀))
      den ≠ ⊥ ∧ normalizedLogNorm den ≤ (costT + costLift + Real.log 2) + Real.log (n:ℝ) ∧
      (∀ v l a b, (replLetters v l a b).totalDegree ≤ 5*finalDegree) ∧
      (∀ v l a b, gridIdealClear den (replLetters v l a b)) ∧
      ∀ v (σ : L →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass σ 1 (replLetters v l i j) ≤
        32^finalDegree * (Fintype.card Y * (gridMassFactor (MarkParam (Fin 2) Empty) finalDegree *
          max (B * ((finalDegree+1:ℕ):ℝ)^degree) right))) →
    (∀ v l a b, ‖algebraMap L (receiveField L p (markedPlace (algebraMap F K)) v) (rawLetters l a b)‖ ≤ H) ∧
    (receivingJet q 0 B 0 0 y = pureCoordinates _ (Q484.JointCrystal.jetDirection I J K) →
    ∀ v l a b, localPair H ε (algebraMap L (receiveField L p (markedPlace (algebraMap F K)) v) (rawLetters l a b))
      (MvPolynomial.eval (sample v) (MvPolynomial.map (algebraMap L (receiveField L p (markedPlace (algebraMap F K)) v)) (replLetters v l a b)))) → target) → target := by
  letI := markedPlace_isMaximal (algebraMap F K) hp.out hπ
  letI := markedPlace_liesOver (algebraMap F K) hp.out hπ
  obtain ⟨A,C,den,arch,conv,hC,cut,familyOver⟩ := frames.physical p hn hb hπ
  refine ⟨A,C,den,arch,conv,hC,cut,?_⟩
  intro L _ _ _
  obtain ⟨lift,iso,compat,T,hT,run⟩ := familyOver L
  refine ⟨lift,iso,compat,T,hT,?_⟩
  intro pt I J fi de ei ej q anchor D₁ c₁ C₁ control m h y d N' nn β G fb db gg ag fg dg idx P fp dp full r J₁ J₀ ne bf
  intro χ ζ freq fw R hr c costU recv height a data poly hv prec M hP hM hsize hχ hζ ha price
  intro σ raw shift small op e m' budget ht degree archT costT harchT hd hTA envT
  intro T₀ corr archU archLift costLift H ε h₀ w right target nextStep
  refine run q anchor control h idx P full r J₁ J₀ χ ζ freq fw R hr c costU recv height a data
    poly hv prec M hP hM hsize hχ hζ ha price shift small budget ht degree archT costT harchT hd hTA envT target ?_
  intro except deleted hsub hbad hdel mask U correction repl family ho left left₀ rawLetters replLetters measures localData
  obtain ⟨E,hE,hcost,hden,hnorm,hdegree,hclear,hmass⟩ := measures
  have det (v) : (T v).det = 1 := by
    apply (lift v).injective
    have hh := congrArg Matrix.det (hT v)
    rw [Matrix.det_fin_two] at hh
    rw [map_one,Matrix.det_fin_two,map_sub,map_mul,map_mul]
    exact hh.trans hb
  obtain ⟨sample,hd',hc',ha',hp',eq⟩ := entry77SubstLocal entry77ShearIdx σ T det
    (fun v l i j => replLetters v l i j) (fun v l i j => σ v (rawLetters l i j))
    _ hdegree hclear hmass localData.2
  exact nextStep except deleted hsub hbad hdel U correction ho sample eq
    ⟨E,hE,hcost,hden,hnorm,hd',hc',ha'⟩ ⟨localData.1,hp'⟩
#print axioms Entry77Frames.sheared
end Q484.Katz
