import Q484.SingleCrystal.DyadicStreamNodeOrbit
import Q484.SingleCrystal.StreamDirectionBox
namespace Q484.NodeVary
open Q484.Upper Q484.JointCrystal
open Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout Q484.Scales Q484.Criterion Filter
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

open NumberField MvPolynomial
open Q484.General Q484.Local
open Q484.SingleCrystal Q484.CompareFull Q484.Corners Q484.TraceNext Q484.HeightGrid
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
open Q484.SingleCrystal Q484.CompareFull Q484.Mixed Q484.Local
open Q484.FourierCut
open Q484.Criterion Q484.Tensor Q484.Scales
open Q484.CrystalFull Q484.General Q484.Upper Q484.Height Q484.Crystal
open Q484.Smooth Q484.Stopping Q484.Main
open Q484.Corners Q484.Compression Q484.Readout Q484.Arch Matrix
open scoped Classical Fin.CommRing
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 40000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true


set_option autoImplicit false
set_option Elab.async false
def StreamNodeJetModelSpec {p d D size M deg₀ E b₀ J₀ side : ℕ} {a₀ z power R : ℝ}
    {K L₀ Γ I I₀ J₁ β : Type} [Field K] [NumberField K] [Field L₀] [Algebra L₀ K]
    [Algebra L₀ ℂ] [Group Γ] [Fintype I] [DecidableEq I] [Fintype β]
    (h : Fin d ≃ Q484.CrystalFull.Letter I) (U : Frame ℂ)
    (f : MvPolynomial (Empty ⊕ Slots I) ℚ) (a : ManyNode I D)
    (lift : I × Fin 5 ↪ MarkParam I₀ J₁) (hL₀ : size ≤ D+1)
    (hsize : size ≤ M^b₀) (hE : 5*b₀+1 ≤ E) (hm : 1 ≤ M)
    (arch : ∀ {D' L : ℕ} (l : I × Fin 5 ↪ MarkParam I₀ J₁)
      (hl : L ≤ D'+1) (x : MarkParam I₀ J₁ → Fin L), L ≤ M^b₀ →
      let y := streamDirectionSmallNode l hl x
      let B := manyBoxBasis h U (fun u => U * manyNodeMatrix ℂ y u)
      ∃ Z : Matrix (Fin d) (Fin d) ℂ, Z * B = 1 ∧
        (∀ i j, ‖B i j‖ ≤ (M:ℝ)^(5*b₀+1)) ∧ (∀ i j, ‖Z i j‖ ≤ (M:ℝ)^(5*b₀+1))) : Prop :=
    let j := 2*p
    let b := d^j
    let N := M^j
    let G := Multiplicative (Fin d → ZMod N)
    let r₀ := Equiv.arrowCongr (Equiv.refl (Fin j)) h
    let w := (streamDirectionGrid h lift p f a K).coeff
    ∀ [NeZero N] (ρ : Γ →* CoordinateAut (Q484.CrystalFull.Letter I) N)
      (ψ : Γ → K →+* ℂ)
      (S₀ : AddSubgroup (Words I p → ZMod N))
      (places : Finset (Ideal (𝓞 K))) (shift : ↥places → Equiv.Perm G)
      (poly : ↥places → BoundedFrequency d M → G → (Fin d → ℕ) → MvPolynomial (MarkParam I₀ J₁) K)
      (n : ℕ) (hn : 0 < n) (hnb : n ≤ b)
      (A : Matrix (Words I p) (Fin n) ℤ) (B' : Matrix (Fin n) (Words I p) ℤ) (hinv : B' * A = 1)
      (enum : Fin b ≃ Words I p)
      (hdir : ∀ (φ : K →ₐ[L₀] ℂ) (node : MarkParam I₀ J₁ → Fin size) g,
        ‖φ.toRingHom (MvPolynomial.eval (fun i => ((node i).val : K)) (w g))‖ ≤ (M:ℝ)^E)
      (orbit : ∀ φ : K →ₐ[L₀] ℂ, ∃ g : Γ, ψ g = φ.toRingHom ∧
        let Sg := S₀.map (orderedTensor (ZMod N) (Q484.CrystalFull.Letter I) j (ρ g)).toAddEquiv.toAddMonoidHom
        Sg.index = M ∧
        (deg₀ : ℝ)^((1:ℝ)/2 + 2*a₀*j*n) *
          (∏ i, ‖fun t => A (enum t) i‖) ≤ ((Sg ⊔ (ColumnMap N A).range).index : ℝ) ∧
        ∀ node : MarkParam I₀ J₁ → Fin size,
        let y := streamDirectionSmallNode lift hL₀ node
        let B := fun _ : Fin j => manyBoxBasis h U (fun s => U * manyNodeMatrix ℂ y s)
        let dir := fun g => φ.toRingHom (MvPolynomial.eval (fun i => ((node i).val : K)) (w g))
        (∀ t i l, ‖B t i l‖ ≤ (M:ℝ)^E) → (∀ g, ‖dir g‖ ≤ (M:ℝ)^E) →
        ∃ u : Fin n → ℂ, (∀ l, ‖u l‖ ≤ (2:ℝ)^(M^2)) ∧
          ∀ g, ‖globalFullTransform B dir g - ∑ l, (A (r₀ g) l : ℂ)*u l‖ ≤ ((2:ℝ)^(M^4))⁻¹)
      (jets : ∀ (v₀ : ↥places) (node : MarkParam I₀ J₁ → Fin size) (g₀ : Γ),
      let y := streamDirectionSmallNode lift hL₀ node
      let M₁ := manyBoxBasis h U (fun s => U * manyNodeMatrix ℂ y s)
      ∃ (Wmax : ℝ) (L H bits : ℕ)
        (bad chart : Finset (Fin d → ZMod N)) (keep : (Fin d → ZMod N) → Prop)
        (Ω : Set (Fin d → ℝ)) (η : ℝ) (σ : Type) (chartMap : (Fin d → ℂ) → σ → ℂ),
      Wmax ≤ 2^(precision a₀ M (deg₀)*R^(10*z)) ∧
      (
      let t₀ := Fintype.card (Fin j × β)
      let mass := (2*(M:ℝ)^2+1)^d*(2:ℝ)^H
      2 ≤ R ∧ 4*⌈R⌉₊^3*t₀ ≤ ⌈R⌉₊^8 ∧ 0 < side ∧ side ≤ N ∧
      (∀ {k₃ : ℕ}, (Fin k₃ ≃ Fin j × β × Fin d) → 4*⌈R⌉₊^3*(4*k₃*L) ≤ side) ∧
      0 ≤ Wmax ∧ (L ≤ M^2 → mass^t₀ ≤ Wmax ∧
        (t₀:ℝ)*(1/2:ℝ)^bits*(mass*(1+fourierRowBound (symbolDirections M₁)*L)^J₀+
          (1/2:ℝ)^bits)^(t₀-1) ≤ (2:ℝ)^(-3*(precision a₀ M (deg₀))*R^power))) ∧
      L ≤ M ^ 2 ∧
      bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)) ∧
      chart.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)) ∧
      (∀ y ∉ chart, keep y) ∧
      (∀ y ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N y)) Ωᶜ) ∧
      (let y := fun i => ((node i).val : K)
       let perm := (curveBoxTransport (manyNodeBoxMatrix N h (ρ g₀)).val (manyNodeBoxMatrix N h (ρ g₀)).isUnit).toEquiv
      retainedJets Ω η L H bits J₀ (symbolDirections M₁) (conjugatePolynomial ((ψ g₀)) 1 chartMap) ∧
      ∀ u, ∃ p : MvPolynomial σ K,
        retainedJets Ω η L H bits J₀ (symbolDirections M₁) (conjugatePolynomial ((ψ g₀)) p chartMap) ∧
        ∀ a : G, keep a.toAdd →
          3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd))) Ωᶜ →
          ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J₀ →
          (ψ g₀) (MvPolynomial.eval y (poly v₀ u (shift v₀ a) i)) =
            holoMultiDeriv (symbolDirections M₁) i (conjugatePolynomial ((ψ g₀)) p chartMap)
              (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)) ),
    ∀ v₀ : ↥places, ∀ (node : MarkParam I₀ J₁ → Fin size) (φ : K →ₐ[L₀] ℂ),
      ∃ (g₀ : Γ) (M₁ : Matrix (Fin d) (Fin d) ℂ)
        (Wmax : ℝ) (L H bits : ℕ)
        (bad chart : Finset (Fin d → ZMod N)) (keep : (Fin d → ZMod N) → Prop)
        (Ω : Set (Fin d → ℝ)) (η : ℝ) (σ : Type) (chartMap : (Fin d → ℂ) → σ → ℂ),
      True ∧ ψ g₀ = φ.toRingHom ∧
      Wmax ≤ 2^(precision a₀ M (deg₀)*R^(10*z)) ∧
      (
      let t₀ := Fintype.card (Fin j × β)
      let mass := (2*(M:ℝ)^2+1)^d*(2:ℝ)^H
      2 ≤ R ∧ 4*⌈R⌉₊^3*t₀ ≤ ⌈R⌉₊^8 ∧ 0 < side ∧ side ≤ N ∧
      (∀ {k₃ : ℕ}, (Fin k₃ ≃ Fin j × β × Fin d) → 4*⌈R⌉₊^3*(4*k₃*L) ≤ side) ∧
      0 ≤ Wmax ∧ (L ≤ M^2 → mass^t₀ ≤ Wmax ∧
        (t₀:ℝ)*(1/2:ℝ)^bits*(mass*(1+fourierRowBound (symbolDirections M₁)*L)^J₀+
          (1/2:ℝ)^bits)^(t₀-1) ≤ (2:ℝ)^(-3*(precision a₀ M (deg₀))*R^power))) ∧
      L ≤ M ^ 2 ∧
      bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)) ∧
      chart.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)) ∧
      (∀ y ∉ chart, keep y) ∧
      (∀ y ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N y)) Ωᶜ) ∧
      (let y := fun i => ((node i).val : K)
       let perm := (curveBoxTransport (manyNodeBoxMatrix N h (ρ g₀)).val (manyNodeBoxMatrix N h (ρ g₀)).isUnit).toEquiv
      retainedJets Ω η L H bits J₀ (symbolDirections M₁) (conjugatePolynomial ((ψ g₀)) 1 chartMap) ∧
      ∀ u, ∃ p : MvPolynomial σ K,
        retainedJets Ω η L H bits J₀ (symbolDirections M₁) (conjugatePolynomial ((ψ g₀)) p chartMap) ∧
        ∀ a : G, keep a.toAdd →
          3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd))) Ωᶜ →
          ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J₀ →
          (ψ g₀) (MvPolynomial.eval y (poly v₀ u (shift v₀ a) i)) =
            holoMultiDeriv (symbolDirections M₁) i (conjugatePolynomial ((ψ g₀)) p chartMap)
              (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)) ∧
      let ι := Fin j → Q484.CrystalFull.Letter I
      let Sg := S₀.map (orderedTensor (ZMod N) (Q484.CrystalFull.Letter I) j (ρ g₀)).toAddEquiv.toAddMonoidHom
      let B := fun _ : Fin j => M₁
      let direction := fun l => ψ g₀ (MvPolynomial.eval (fun i => ((node i).val : K)) (w l))
      ∃ (n₀ : ℕ) (A' : Matrix ι (Fin n₀) ℤ) (enum : Fin b ≃ ι)
        (B' : Matrix (Fin n₀) ι ℤ) (L : Fin j → Matrix (Fin d) (Fin d) ℂ) (u : Fin n₀ → ℂ),
      let v := fun t y => A' (enum y) t
      0 < n₀ ∧ n₀ ≤ b ∧ B' * A' = 1 ∧
      (∀ g, ‖direction g‖ ≤ (M:ℝ)^E) ∧
      (∀ t, L t * B t = 1) ∧ (∀ t i j, ‖B t i j‖ ≤ (M:ℝ)^E) ∧
      (∀ t i j, ‖L t i j‖ ≤ (M:ℝ)^E) ∧ (∀ t, ‖u t‖ ≤ (2:ℝ)^(M^2)) ∧
      (∀ g, ‖globalFullTransform B direction g - ∑ t, (A' (r₀ g) t : ℂ)*u t‖ ≤ ((2:ℝ)^(M^4))⁻¹) ∧
      Sg.index = M ∧
      (deg₀ : ℝ)^((1/2:ℝ) + 2*a₀*j*(n₀ : ℝ)) * (∏ j, ‖v j‖) ≤
        ((Sg ⊔ (ColumnMap N A').range).index : ℝ)

theorem streamNodeJetModel {p d D size M deg₀ E b₀ J₀ side : ℕ} {a₀ z power R : ℝ}
    {K L₀ Γ I I₀ J₁ β : Type} [Field K] [NumberField K] [Field L₀] [Algebra L₀ K]
    [Algebra L₀ ℂ] [Group Γ] [Fintype I] [DecidableEq I] [Fintype β]
    (h : Fin d ≃ Q484.CrystalFull.Letter I) (U : Frame ℂ)
    (f : MvPolynomial (Empty ⊕ Slots I) ℚ) (a : ManyNode I D)
    (lift : I × Fin 5 ↪ MarkParam I₀ J₁) (hL₀ : size ≤ D+1)
    (hsize : size ≤ M^b₀) (hE : 5*b₀+1 ≤ E) (hm : 1 ≤ M)
    (arch : ∀ {D' L : ℕ} (l : I × Fin 5 ↪ MarkParam I₀ J₁)
      (hl : L ≤ D'+1) (x : MarkParam I₀ J₁ → Fin L), L ≤ M^b₀ →
      let y := streamDirectionSmallNode l hl x
      let B := manyBoxBasis h U (fun u => U * manyNodeMatrix ℂ y u)
      ∃ Z : Matrix (Fin d) (Fin d) ℂ, Z * B = 1 ∧
        (∀ i j, ‖B i j‖ ≤ (M:ℝ)^(5*b₀+1)) ∧ (∀ i j, ‖Z i j‖ ≤ (M:ℝ)^(5*b₀+1))) :
    StreamNodeJetModelSpec (p:=p) (β:=β) (K:=K) (L₀:=L₀) (Γ:=Γ) (deg₀:=deg₀) (J₀:=J₀) (side:=side) (a₀:=a₀) (z:=z) (power:=power) (R:=R) h U f a lift hL₀ hsize hE hm arch := by
  unfold StreamNodeJetModelSpec
  intro j b N G r₀ w _ ρ ψ S₀ places shift poly n hn hnb A B' hinv enum hdir orbit jets v₀ node φ
  have h_orbit := orbit φ
  obtain ⟨g₀,hg⟩ := h_orbit
  refine hg.elim fun hφ hg => ?_
  refine hg.elim fun hindex hg => ?_
  refine hg.elim fun hprod model => ?_
  refine (arch lift hL₀ node hsize).elim fun Z hz => ?_
  obtain ⟨hZ,hB,hI⟩ := hz
  have he := pow_le_pow_right₀ (show (1:ℝ) ≤ M by exact_mod_cast hm) hE
  refine (model node (fun _ i l => (hB i l).trans he) (hdir φ node)).elim fun u hue => ?_
  obtain ⟨hu,happrox⟩ := hue
  have hj := jets v₀ node g₀
  refine hj.elim fun Wmax hj => ?_
  refine hj.elim fun L hj => ?_
  refine hj.elim fun H hj => ?_
  refine hj.elim fun bits hj => ?_
  refine hj.elim fun bad hj => ?_
  refine hj.elim fun chart hj => ?_
  refine hj.elim fun keep hj => ?_
  refine hj.elim fun Ω hj => ?_
  refine hj.elim fun η hj => ?_
  refine hj.elim fun σ hj => ?_
  refine hj.elim fun chartMap hj => ?_
  obtain ⟨hmax,budget,hL,hsmall,hchart,hk,hpoint,hjet⟩ := hj
  refine ⟨g₀,manyBoxBasis h U (fun s => U * manyNodeMatrix ℂ (streamDirectionSmallNode lift hL₀ node) s),
    Wmax,L,H,bits,bad,chart,keep,Ω,η,σ,chartMap,trivial,hφ,hmax,budget,hL,hsmall,hchart,hk,hpoint,hjet,
    n,A,enum,B',fun _ => Z,u,hn,hnb,hinv,?_,fun _ => hZ,fun _ i l => (hB i l).trans he,
    fun _ i l => (hI i l).trans he,hu,?_,hindex,hprod⟩
  · rw [hφ]
    exact hdir φ node
  · rw [hφ]
    exact happrox

#print axioms streamNodeJetModel
end Q484.NodeVary

