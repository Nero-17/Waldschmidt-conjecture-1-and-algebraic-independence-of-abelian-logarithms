import Q484.MixedFull.ArbitraryOrbit
import Q484.CompareFull.MovingHeight
import Q484.Quant.Galois
import Q484.Smooth.GlobalCosetDirection
namespace Q484.CompareFull
open Q484.Mixed
open Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ} {L : Type} [Field L] [NumberField L]

noncomputable def autoTensor (K : Type) [Field K] [Algebra L K] (k : ℕ)
    (e : Fin d → L) (i : Fin k → Fin d) : K :=
  algebraMap L K (∏ a, e (i a))

theorem autoOrigin (k : ℕ) (e : Fin d → L) :
    ∃ (c₀ : ℕ) (b : ℝ), 0 < c₀ ∧ 1 ≤ b ∧ ∀ (K : Type) [Field K] [Algebra L K],
      (∀ i, (c₀:K)*autoTensor K k e i ∈ (integralClosure ℤ K).toSubring) ∧
      (∀ ψ : K →+* ℂ, ∀ i, ‖ψ (autoTensor K k e i)‖ ≤ b) := by
  obtain ⟨c₀,hc,b,hb,hd,ha⟩ := movingHeightConstants (fun i : Fin k → Fin d => ∏ a, e (i a))
  exact ⟨c₀,b,hc,hb,fun K _ _ => movingHeightMap (algebraMap L K) _ hd ha⟩

variable {F : Type} [Field F] [NumberField F] [Algebra L F] [IsScalarTower ℚ L F]

theorem autoOriginPure (k : ℕ) (e : Fin d → L) (σ₀ : F →ₐ[ℚ] ℂ) (γ : F ≃ₐ[L] F)
    (i : Fin k → Fin d) :
    orbitEmbedding σ₀ γ (autoTensor F k e i) =
      ∏ a, σ₀ (algebraMap L F (e (i a))) := by
  change σ₀ (γ (algebraMap L F (∏ a, e (i a)))) = _
  rw [γ.commutes, map_prod, map_prod]

theorem autoOriginAct {k : ℕ} (e : Fin d → L) (σ₀ : F →ₐ[ℚ] ℂ) (γ : F ≃ₐ[L] F)
    (M : Fin k → Matrix (Fin d) (Fin d) ℂ) (direction : Fin d → ℂ)
    (act : ∀ a, (M a).transpose.mulVec (fun j => σ₀ (algebraMap L F (e j))) = direction) :
    globalFullTransform M (fun i => orbitEmbedding σ₀ γ (autoTensor F k e i)) =
      fun i => ∏ a, direction (i a) := by
  rw [funext (autoOriginPure k e σ₀ γ)]
  funext i
  rw [globalFullTransform_pure M (fun _ j => σ₀ (algebraMap L F (e j))) i]
  exact Finset.prod_congr rfl fun a _ => congrFun (act a) (i a)

variable {k m : ℕ} [NeZero (m^k)]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
local notation "Copies" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × Copies)
local notation "A₀" => (JetIndex d (jetOrder m) × G)
local notation "I₀" => (JetIndex d (jetOrder m) × (Fin d → Fin (m^k)))

open Q484.ChartPhysical Q484.FourierCut

theorem autoOriginOrbit (e : Fin d → L) (σ₀ : F →ₐ[ℚ] ℂ) (γ : F ≃ₐ[L] F)
    (D E : ℝ) (power : ℕ) (K C : ℝ)
    (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (direction : Fin d → ℂ)
    (left : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F)
    (M : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (act : ∀ a, (M a).transpose.mulVec (fun j => σ₀ (algebraMap L F (e j))) = direction)
    {b : ℝ} (hall : ∀ ψ : F →+* ℂ, ∀ i, ‖ψ (autoTensor F k e i)‖ ≤ b)
    (hb : b ≤ (m:ℝ)^power)
    (boxes :
  ∃ (V : Fin k → Matrix (Fin d) (Fin d) ℂ) (Cell : Type) (cell : R₀ → I₀ → Cell) (L : ℕ),
    (∀ t, V t * M t = 1) ∧

    (∀ t i j, ‖M t i j‖ ≤ (m:ℝ)^power) ∧
    (∀ t i j, ‖V t i j‖ ≤ (m:ℝ)^power) ∧
    (0 < L) ∧
    (∀ r x y, cell r x = cell r y → ∀ j,
      (Q484.Arch.frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val) x j -
       Q484.Arch.frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val) y j).natAbs ≤ L) ∧
    let P := (m:ℝ)*D^(2*exponent d k)
    (L : ℝ) ≤ P*(smoothR m)^C ∧
    (∀ r u,
      let basis := signedColumns (jetOrder m) (fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
        (symbolDirections (M r.1)) (frequency (N := m^k) (fun i : JetIndex d (jetOrder m) => i.val))
      ∃ (inv : Matrix I₀ A₀ ℂ) (err : Matrix A₀ A₀ ℂ) (B Z : Matrix I₀ I₀ ℂ),
      inv * basis = 1 ∧
      inv * ((left r u).map (orbitEmbedding σ₀ γ).toRingHom - err) * basis = B + Z ∧
      (∀ x y, cell r x ≠ cell r y → B x y = 0) ∧
      (Z.rank : ℝ) ≤ K*((smoothR m)^30)⁻¹*Fintype.card A₀ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(P*(smoothR m)^(2:ℝ))) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ 2^(P*(smoothR m)^C))) :
    ArbitraryOrbit (m := m) D E power K C g (orbitEmbedding σ₀ γ).toRingHom
      direction (autoTensor F k e) left := by
  obtain ⟨V,Cell,cell,size,hVM,rest⟩ := boxes
  exact ⟨M,fun _ j => σ₀ (algebraMap L F (e j)),autoOriginPure k e σ₀ γ,act,
    V,Cell,cell,size,hVM,fun i => (hall (orbitEmbedding σ₀ γ).toRingHom i).trans hb,rest⟩

#print axioms autoOrigin
#print axioms autoOriginAct
#print axioms autoOriginOrbit
end Q484.CompareFull

