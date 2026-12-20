import Q484.OneEquation.ConsecutiveGrid
import Q484.MixedFull.NodePower
import Q484.QuantFull.AnalyticProduct
namespace Q484.CompareFull
open Q484.QuantTheta Q484.Main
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
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16384


open NumberField

open Q484.Stopping

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000000
open Q484.PositiveSection
open Q484.OneEquation
open scoped Matrix
set_option linter.unusedVariables false
open Q484.Division Q484.Local
open Q484.Mixed
open Q484.ChartPhysical Q484.FourierCut Q484.Arch
def MixedAnalyticNodes (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    (M : ℕ → ℕ) (D : ℕ → ℕ) (k d p e₁ : ℕ) [Fact p.Prime] (E₀ K₀ C₀ accuracy : ℝ)
    (I₁ T₂ : Type) [Fintype I₁] [Fintype T₂] [DecidableEq I₁] [DecidableEq T₂]
    (origin : (Fin k → Fin d) → L) (tensor : (Fin k → Fin d) → MvPolynomial (I₁ ⊕ T₂) L)
    (b₀ cGrid : ℝ) (a : ℕ) (u T A C : ℝ) (i₀ : ℕ)
    (matrix : Matrix (Fin d) (Fin d) (MvPolynomial (I₁ ⊕ T₂) L)) (tangent : Matrix (Fin d) (Fin d) ℂ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (M i₀^k)))
    {E : Type} [Field E] (ι : L →+* E) (Γ : (I₁ ⊕ T₂) → E)
    (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})] : Prop :=
    let m := M i₀
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := jetOrder m
    let slots := k*(⌈X m^3⌉₊*d)
    let G := Multiplicative (Fin d → ZMod N)
    ∀ [NeZero N] [Nonempty β] {K : Type}
    [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
    (σ₀ : K →ₐ[ℚ] ℂ)
    (hindex : S.index = m)
    (U V : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, V a * U a = 1),
    let h₀ := fun i => algebraMap L K (origin i)
    ∀ (hsampled : sampledBounds (globalFullTransform U (fun j => σ₀ (h₀ j))) m a N S)
    (ζ : K) (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1)
    {B : ℝ} (hB : 1 ≤ B) (hB' : B ≤ (m:ℝ)^A)
    (hU : ∀ a i j, ‖U a i j‖ ≤ B) (hV : ∀ a i j, ‖V a i j‖ ≤ B)
    (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    {bad : ℕ} (hbad : (bad:ℝ) ≤ C*(R^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
    (hleft : ∀ χ : G → G →* Kˣ, (∀ x y, (χ x y : K) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ r w, ∃ L' E' : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (left r w).map σ₀.toRingHom = frequencyIdeal σ₀.toRingHom (fun _ => χ) divisionQ divisionQ_bijective (fun a => U a.1) J₀ r w + L' + E' ∧
      L'.rank ≤ bad ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*R^T)))
    (hjoint : jointEnvelope (K := K) (fun z => ∃ r w i j, left r w i j = z)
      ((m:ℝ)*R^u*Real.log 2))
    (hsize : ∀ r w (τ : K →+* ℂ) i j, ‖τ (left r w i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^u)),
    let scale := (m:ℝ)*(D i₀:ℝ)^(2*exponent d k)
    let sz := ⌊scale*R^cGrid⌋₊+1
    let places := primesOverFinset v₀ (𝓞 K)
    let Kv := receiveField K p v₀
    let embed := fun v => algebraMap K (receiveField K p v₀ v)
    ∀ (hfield : (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (M i₀:ℝ)^e₁)
    (fw : Q484.Local.complexBallApproximation K)
    (ρ : ∀ v, E →+* Kv v)
    (hcompat : ∀ v x, ρ v (ι x) = embed v (algebraMap L K x))
    (hZ : ∀ v r w a b, ‖embed v (left r w a b)‖ ≤ (2:ℝ)^((m:ℝ)*R^u)),
    let I := JetIndex d J₀ × G
    let Ω := (Fin k × β) × BoundedFrequency d m
    let limit := scale*R^(b₀-1)
    let point := fun v x => ρ v (Γ x)
    ∀ (W : Type) [Fintype W] [DecidableEq W]
    (e₀ : G ≃ W) (shift : Ideal (𝓞 K) → Equiv.Perm W)
    (a : Ω → W → (Fin d → ℕ) → K)
    (P : Ω → W → (Fin d → ℕ) → MvPolynomial (I₁ ⊕ T₂) K)
    (cut : ℕ) (hN : ¬p ∣ N)
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hrad : r^(p-1) ≤ (p:ℝ)⁻¹)
    (hu : ∀ v i, ‖point v (.inr i)‖ ≤ r/2) (row : W → ℕ)
    (ζ y₀ : W → T₂ → Kˣ) (hζ : ∀ y i, (ζ y i : K)^N = 1)
    (hy : ∀ v y i, embed v (y₀ y i : K) =
      NormedSpace.exp (((row (shift v.val y) : Kv v) / N) * point v (.inr i)) * embed v (ζ (shift v.val y) i : K))
    (χ : Ω → T₂ → ℤ) (t₀ : Fin d) (weights : Ω → Fin d → ℤ)
    (proj trim : Matrix (JetIndex d J₀ × W) (JetIndex d J₀ × W) K)
    (except : ↥places → Ω → Finset W) (deleted D₁ : ℕ)
    (H cost A B ε H₁ H₃ A₁ : ℝ) (hBr : 1 ≤ B*r) (hweights : ∀ u i, |(weights u i : ℝ)| ≤ A₁)
    (hc : J₀ ≤ cut) (hB : 1 ≤ B) (hrw : ∀ y, row y ≤ N) (hχ : ∀ u, (∑ i, |(χ u i : ℝ)|) ≤ A₁)
    (hD : D₁+(cut+J₀*1) ≤ ⌊scale*R^b₀⌋₊) (herr : max (ε*B^J₀) (A*((1/2:ℝ)^(cut+1)*B^J₀)) ≤ (2:ℝ)^(-40*scale))
    (hp : ∀ u y j, (∑ i, j i) ≤ J₀ → (P u y j).totalDegree ≤ D₁)
    (hbad : ∀ v u, Fintype.card (JetIndex d J₀) * (except v u).card ≤ deleted)
    (hH : 0 ≤ H) (hlim : H ≤ limit) (hcost : cost ≤ limit),
    let w := fun u (_ : W) i => (weights u i : K)
    let W₁ := fun u (y : W) => markedWeight I₁ (χ u) t₀ (w u y)
    let b := fun u y => torusJet (y₀ y) (χ u) (w u y)
    let Q := fun u y j => correctedTorusJet I₁ (row y) N (ζ y) (χ u) t₀ (W₁ u y) cut j
    let Y := JetIndex d J₀ × W
    let π₀ := fun v => productPerm d J₀ (shift v)
    let Z := fun u => productJet J₀ (fun y => Q484.Mixed.jetConvolution (a u y) (b u y))
    let raw := fun u => productJet J₀ (fun y => Q484.Mixed.jetConvolution (P u y) (Q u y))
    let φ := fun v => (MvPolynomial.eval (point v)).comp (MvPolynomial.map (embed v))
    let sample := fun (v : ↥places) u => ((waveShear (π₀ v.val) (raw u)).map
      (MvPolynomial.map (embed v))).map (MvPolynomial.eval (point v))
    (∀ v u y, y ∉ except v u → ∀ j, (∑ i, j i) ≤ J₀ →
      ‖embed v (a u y j) - φ v (P u (shift v.val y) j)‖ ≤ ε ∧
      ‖φ v (P u (shift v.val y) j)‖ ≤ A) →
    (∀ v u i j, ‖embed v ((Z u * proj) i j)‖ ≤ (2:ℝ)^H) →
    (∀ u (σ : K →+* ℂ) i j d,
      ‖σ (((raw u * trim.map (MvPolynomial.C : K →+* MvPolynomial (I₁ ⊕ T₂) K) : Matrix Y Y (MvPolynomial (I₁ ⊕ T₂) K)) i j).coeff d)‖ ≤ (2:ℝ)^limit) →
    (jointEnvelope (K := K) (fun z => ∃ u i j d,
      ((raw u * trim.map (MvPolynomial.C : K →+* MvPolynomial (I₁ ⊕ T₂) K) : Matrix Y Y (MvPolynomial (I₁ ⊕ T₂) K)) i j).coeff d = z) cost ∨
    (jointEnvelope (K := K) (fun z => ∃ u y j, (∑ i, j i) ≤ J₀ ∧ ∃ m, (P u y j).coeff m = z) H₁ ∧
    jointEnvelope (K := K) (fun z => ∃ i j, trim i j = z) H₃ ∧
    H₁ + ((Real.log ((N ^ cut * cut.factorial : ℕ) : ℝ) + cut * Real.log (max 1 A₁)) +
        (Real.log (J₀.factorial : ℝ) + J₀ * Real.log (max 1 A₁)) +
        Real.log (((Fintype.card (Fin (cut+1)) : ℝ) + 1) *
          ((cut : ℝ) + 1) ^ Fintype.card (I₁ ⊕ T₂)) +
        (J₀ * (Real.log (max 1 A₁) + Real.log (2 * ((1 : ℝ) + 1) ^ Fintype.card (I₁ ⊕ T₂))) + Real.log (J₀.factorial : ℝ)) +
        Real.log (((Fintype.card (JetIndex d (J₀+1)) : ℝ) + 1) *
          ((cut : ℝ) + 1) ^ Fintype.card (I₁ ⊕ T₂))) + Real.log (((Fintype.card (JetIndex d (J₀+1)) : ℝ) + 1) *
      ((D₁ : ℝ) + 1) ^ Fintype.card (I₁ ⊕ T₂)) + H₃ + Real.log ((Fintype.card Y : ℝ) + 1) ≤ cost)) →
    (∀ v u i j, ‖(sample v u * (waveShear (π₀ v.val) trim).map (embed v)) i j‖ ≤ (2:ℝ)^H) →
    let e := Equiv.prodCongr (Equiv.refl (JetIndex d J₀)) e₀
    let perm := fun v => (e.trans (π₀ v)).trans e.symm
    let raw' := fun u => (raw u).submatrix e e
    ∀ (hproj : ∀ r w, left r w = (Z (r,w) * proj).submatrix e e)
    (base extra : ℝ) (hsplit : K₀ = base + extra)
    (ℓ a₀ a₁ : ℕ) (hl : 0 < ℓ) (hs : 1 ≤ R)
    (hn : ℓ * ⌊R⌋₊^40 ≤ N) (ha : (2:ℝ)^30*a₀ ≤ base) (ha₁ : (2:ℝ)^30*a₁ ≤ extra)
    (hb : (deleted + (1-proj).rank + 2*(1-trim).rank)*⌊R⌋₊^31 ≤ a₁ * Fintype.card I)
    (hside : (3 * (ℓ * ⌊R⌋₊^40) : ℕ) ≤ scale*R^C₀)
    (hm : ℓ ≤ m^2) (hcount : 2*d+2 ≤ a₀)
    (node : ∀ v ∈ places, ∀ (i : (I₁ ⊕ T₂) → Fin sz) (φ : K →ₐ[L] ℂ),
      let x := fun a => ((i a).val : ℤ)
      let M := fun _ : Fin k =>
        (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun a => (x a : ℂ))))ᵀ
      let left : Fin k × β → BoundedFrequency d m → Matrix I I K := fun r w => (waveShear (perm v) (raw' (r,w))).map (MvPolynomial.eval (fun a => (x a : K)))
      let I₀ := JetIndex d J₀ × (Fin d → Fin N)
      ∃ g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ,
    (∀ (r : Fin k × β) (u : BoundedFrequency d m),
      AnalyticRow J₀ m ℓ ⌊R⌋₊ φ.toRingHom (fun a => (x a : K)) g (M r.1) e₀ (shift v)
        (P (r,u)) row ζ (χ (r,u)) t₀ (w (r,u) (e₀ 1)) cut
        ((2:ℝ)^(-(scale*R^(max (E₀+3) accuracy + 4)))) (2^(scale*R^C₀)))), False

theorem mixedAnalyticNodes (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    (M : ℕ → ℕ) (D : ℕ → ℕ) (k d p e₁ : ℕ) [Fact p.Prime] (E₀ K₀ C₀ accuracy : ℝ)
    (I₁ T₂ : Type) [Fintype I₁] [Fintype T₂] [DecidableEq I₁] [DecidableEq T₂]
    (origin : (Fin k → Fin d) → L) (tensor : (Fin k → Fin d) → MvPolynomial (I₁ ⊕ T₂) L)
    (b₀ cGrid : ℝ) (a : ℕ) (u T A C : ℝ) (i₀ : ℕ)
    (matrix : Matrix (Fin d) (Fin d) (MvPolynomial (I₁ ⊕ T₂) L)) (tangent : Matrix (Fin d) (Fin d) ℂ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (M i₀^k)))
    {E : Type} [Field E] (ι : L →+* E) (Γ : (I₁ ⊕ T₂) → E)
    (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (run : NodeGrid L M D k d p e₁ E₀ K₀ C₀ accuracy (I₁ ⊕ T₂) origin tensor b₀ cGrid a u T A C i₀
      matrix tangent S ι Γ v₀) :
    MixedAnalyticNodes L M D k d p e₁ E₀ K₀ C₀ accuracy I₁ T₂ origin tensor b₀ cGrid a u T A C i₀ matrix tangent S ι Γ v₀ := by
  unfold MixedAnalyticNodes
  intro m N β R J₀ slots G nz nb K _ _ _ _
    σ₀ hindex U V hDM h₀ hsampled ζ hζ hroot
    bound hB₀ hB₁ hU hV left bad hbad hleft hjoint hsize scale sz places Kv embed hfield fw ρ hcompat hZ
    I Ω limit point
    W _ _ e₀ shift a P cut hN rad hr hr1 hrad hu row ζ₁ y₀ hζ₁ hy
    χ t₀ weights proj trim except deleted D₁ H cost A B ε H₁ H₃ A₁ hBr hweights hc hB hrw hχ hD herr hp hbad' hH hlim hcost
    w W₁ b Q Y π₀ Z raw φ sample ha hz arch height
    hsample e perm raw' hproj base extra hsplit l c₀ c₁ hpos hR hN₁ ha₀ ha₁ hbad₁ hside₁ hm hcount node
  have pn : (1:ℝ) < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpv (v : ↥places) : ‖(p : Kv v)‖ = (p:ℝ)⁻¹ := receive_norm_cast K p v₀ v
  have hsmall (v : ↥places) : ‖(p : Kv v)‖ < 1 := by rw [hpv]; exact inv_lt_one_of_one_lt₀ pn
  have hrp (v : ↥places) : rad^(p-1) ≤ ‖(p : Kv v)‖ := by rw [hpv]; exact hrad
  letI : ∀ v, NontriviallyNormedField (Kv v) := fun v =>
    { (inferInstance : NormedField (Kv v)) with non_trivial := ⟨(p : Kv v)⁻¹, by
        rw [norm_inv, hpv, inv_inv]; exact pn⟩ }
  obtain ⟨hW,hb⟩ := integerWeight places Kv embed point p (Fact.out : p.Prime) rad hr hr1 hsmall hrp hu χ t₀ weights hBr
  have hclose := correctedSamples places Kv embed point shift p N cut (Fact.out : p.Prime)
    hN rad hr hr1 hsmall hrp hu row ζ₁ y₀ hζ₁ hy χ t₀ w W₁ hc hB
    (fun v u _ i => hW v u i) (fun v u _ i => hb v u i)
  have hdeg : ∀ u y j, (∑ i, j i) ≤ J₀ → (Q u y j).totalDegree ≤ cut + J₀*1 :=
    fun u y j hj => correctedTorusJet_degree _ _ _ _ _ _ _ _ hj (fun i => markedWeight_degree _ _ _ _)
  have hraw : jointEnvelope (K := K) (fun z => ∃ u i j d,
      ((raw u * trim.map (MvPolynomial.C : K →+* MvPolynomial (I₁ ⊕ T₂) K) : Matrix Y Y (MvPolynomial (I₁ ⊕ T₂) K)) i j).coeff d = z) cost := by
    rcases height with h | ⟨hP,htrim,hsum⟩
    · exact h
    have hj := correctedJoint J₀ cut N 1 A₁ (Real.log (max 1 A₁)) row ζ₁ χ t₀ W₁ (NeZero.pos N) hrw hζ₁ hχ (fun u y i => markedWeight_degree _ _ _ _)
      (markedWeightHeight K I₁ A₁ χ t₀ (fun u (_ : W) => weights u) hχ (fun u _ i => hweights u i))
      P D₁ H₁ hp hP trim H₃ htrim
    exact hj.2.mono (fun _ h => h) hsum
  obtain ⟨original,eqn,hd,hu₀,hnorm,har,ht,hc',hcorrect,rp,rt⟩ :=
    productBeforeLift places Kv embed point e shift a b P Q proj trim except deleted ⌊scale*R^b₀⌋₊
      D₁ (cut+J₀*1) H scale cost limit A (B^J₀) ε ((1/2:ℝ)^(cut+1)*B^J₀) hD herr hp hdeg hbad'
      ha (fun v u y _ j hj => hclose v u y j hj) hz arch hraw hsample
  refine run σ₀ hindex U V hDM hsampled ζ hζ hroot hB₀ hB₁ hU hV left hbad hleft hjoint hsize
    hfield fw ρ hcompat hZ perm raw'
    (fun u => (Z u).submatrix e e) (proj.submatrix e e) (trim.submatrix e e)
    (fun r w => (hproj r w).trans (eqn (r,w))) original deleted H cost hH hlim hcost hd hu₀
    hnorm har ht hc' hcorrect base extra hsplit l c₀ c₁ hpos hR hN₁ ha₀ ha₁ ?_ hside₁ ?_
  · rw [rp,rt]
    exact hbad₁
  intro v hv i ψ x M₁ left₁ I₀
  obtain ⟨g₁,rows⟩ := node v hv i ψ
  refine ⟨g₁,?_⟩
  intro r u basis
  obtain ⟨V,prm,flat,s₀,L₀,chart,deleted₁,Ω₁,η,H₀,bits,f,hVM,hp₁,hc₁,ht,hjet,ht₀,hw,hε,hW,htube,hg⟩ :=
    rows r u
  obtain ⟨inv,err,block,Z₁,h₁,h₂,h₃,h₄,h₅,h₆⟩ :=
    markedTorusGridBox (J:=J₀) (m:=m) ψ.toRingHom (fun a => (x a : K))
      g₁ (M₁ r.1) V hVM hpos (Nat.floor_pos.mpr hR) hN₁ hm e₀ (shift v) prm flat hp₁
      (P (r,u)) row ζ₁ (χ (r,u)) t₀ (w (r,u) (e₀ 1)) cut s₀ L₀ chart deleted₁ hc₁ ht
      f hjet ht₀ hw hε hW htube hg
  exact ⟨inv,err,block,Z₁,h₁,h₂,h₃,h₄.trans (Nat.mul_le_mul_right _ hcount),h₅,h₆⟩

#print axioms mixedAnalyticNodes
end Q484.CompareFull


