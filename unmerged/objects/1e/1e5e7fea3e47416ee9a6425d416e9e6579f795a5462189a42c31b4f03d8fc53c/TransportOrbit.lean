import Q484.SignedFull.OrbitReindex
import Q484.CompareFull.TransportFamily
import Q484.CompareFull.TransportLetters

namespace Q484.CompareFull
open Q484.Smooth Q484.Corners Q484.Compression Q484.Tensor Q484.TraceNext
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k d N m L J : ℕ} [NeZero N] {β σ G Ξ : Type}
    [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ]
    [Group G] [Fintype G] [DecidableEq G]
    (κ : (ZMod N)ˣ) (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N)) (full : Finset σ)

local notation "Y₀" => Subtype (allowedLabels β (S : Set ((Fin k → Fin d) → ZMod N)))
local notation "Y₁" => Subtype (allowedLabels β (relabelGroup g S : Set ((Fin k → Fin d) → ZMod N)))
local notation "T₁" => RetainedBox full m L
local notation "I" => (Fin k × β)
local notation "X₀" => (Y₀ × ((T₁ × (I → G)) × (I → JetIndex d J)))

open Q484.MovingCompare Q484.Quant Q484.Spectral
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K]
theorem transport_orbit_letters (hs : S.index = m)
    (v : ↥(allSelections (Fin k) (β × Fin d)) → σ → ℂ)
    (χ : I → G → G →* ℂˣ) (q : I → G → Fin d → ZMod N)
    (hq : ∀ r, Function.Bijective (q r))
    (s : Ξ → ℤ) (shift : Ξ → Prop) (reg : Ξ → I)
    (τ : K →ₐ[ℚ] ℂ) (γ : K ≃ₐ[F] K) (Z : Ξ → Matrix X₀ X₀ K)
    (right : ∀ l, ¬shift l → (Z l).map (orbitEmbedding τ γ) = globalBlocks (fun x : Y₀ =>
      globalJet full m L J (fun i j => (s l : ℂ)*v i j) χ (ZMod.stdAddChar κ.val ^ s l) q x.val)) :
    (relabelGroup g S).index = m ∧
    (∀ r, Function.Bijective (globalFrequencies κ (↑g⁻¹) q r)) ∧
    ∃ p : Y₀ ≃ Y₁, (∀ l, (p l).val = globalRelabel κ g.val l.val) ∧
      let f := p.symm.prodCongr (Equiv.refl ((T₁ × (I → G)) × (I → JetIndex d J)))
      let Z' := fun l => (Z l).submatrix f f
      (∀ l M, (Z l).map (orbitEmbedding τ γ) = originalShift T₁ Y₀ (reg l) M →
        (Z' l).map (orbitEmbedding τ γ) = originalShift T₁ Y₁ (reg l) M) ∧
      (∀ l, ¬shift l → (Z' l).map (orbitEmbedding τ γ) = globalBlocks (fun x : Y₁ =>
        globalJet full m L J (fun i j => (s l : ℂ)*v i j) χ (ZMod.stdAddChar (1 : ZMod N) ^ s l)
          (globalFrequencies κ (↑g⁻¹) q) x.val)) ∧
      ∀ (n r : ℕ) (x : ℝ) (digits : Fin (n*r) × Bool → ℤ → List Ξ)
        (u : OrbitLetters τ γ x Z' digits),
        ∃ w : OrbitLetters τ γ x Z digits,
          w.U = u.U ∧ w.V = u.V ∧ w.cost = u.cost ∧
          (∀ a, (w.error a).rank = (u.error a).rank) ∧
          Fintype.card w.A = Fintype.card u.A ∧ Fintype.card w.I = Fintype.card u.I ∧
          Fintype.card w.H = Fintype.card u.H ∧ w.digitSize = u.digitSize ∧
          w.digitError = u.digitError ∧ w.matrixSize = u.matrixSize := by
  obtain ⟨hi,hq',p,hp,hl,hr⟩ := transport_family κ g S full hs v χ q hq s shift reg
    (fun l => (Z l).map (orbitEmbedding τ γ)) right
  refine ⟨hi,hq',p,hp,?_⟩
  intro f Z'
  refine ⟨hl,hr,?_⟩
  intro n r x digits u
  apply u.exists_reindex f.symm
  intro a
  ext i j : 1
  simp only [Z', Matrix.submatrix_apply, Equiv.apply_symm_apply]
end Q484.CompareFull

