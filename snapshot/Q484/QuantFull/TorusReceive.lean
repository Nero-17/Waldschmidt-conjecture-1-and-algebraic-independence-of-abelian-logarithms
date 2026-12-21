import Q484.Mixed.ReceivingVector
import Q484.General.MarkAutomorphism
import Q484.Mixed.ExpTail
import Q484.Mixed.DivisionDisk

open scoped CategoryTheory.MonObj
namespace Q484.QuantTheta
open Q484.Geometry Q484.Mixed Q484.General Q484.Readout NormedSpace
noncomputable section

variable {K F L V T : Type} [Field K] [Field F] [Algebra K F]
  {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
  (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)

def gridRoot (x : FullGrid (Fin n ⊕ T) N) := (label x.2.1).2.toMul

def gridTorus (Q : vectorPoints E T F) (x : FullGrid (Fin n ⊕ T) N) :=
  (x.1.val • Q + label x.2.1).2.toMul

theorem gridRoot_pow (x : FullGrid (Fin n ⊕ T) N) (i : T) :
    (gridRoot label x i : F)^N = 1 := by
  have h : N • x.2.1 = 0 := by
    funext j
    simp [Pi.smul_apply, nsmul_eq_mul]
  have ht : N • label x.2.1 = 0 := by rw [← map_nsmul, h, map_zero]
  have hu : gridRoot label x ^ N = 1 :=
    congrArg (fun z : vectorPoints E T F => z.2.toMul) ht
  rw [← Units.val_pow_eq_pow_val]
  exact congrArg (fun z : Fˣ => (z : F)) (congrFun hu i)

variable [NontriviallyNormedField L] [CharZero L] [Algebra K L]
  [NontriviallyNormedField V] [CharZero V] [CompleteSpace V] [CompleteSpace L]
  [IsUltrametricDist V] [IsUltrametricDist L]

theorem gridTorus_receive (Q : vectorPoints E T F) (z : vectorPoints E T L)
    (w : T → L) (hexp : ∀ (j : ℕ) i, ((j • z).2.toMul i : L) =
      exp (((j : L) / N) * w i))
    (σ : F →ₐ[K] L) (b : Fin n ⊕ T → ZMod N)
    (hshift : ∀ (j : ℕ) x, receivingVector E T σ (j • Q + label x) =
      j • z + receivingVector E T σ (label (x + j • b)))
    (embed : F →+* V) (φ : V →+* L) (iso : Isometry φ)
    (compat : ∀ a, φ (embed a) = σ a)
    (point : Fin n ⊕ T → V) (hpoint : ∀ i, φ (point (.inr i)) = w i)
    {p : ℕ} (hp : p.Prime) (hn : ¬ p ∣ N) (hs : ‖(p : V)‖ < 1)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hrad : r^(p-1) ≤ ‖(p : V)‖)
    (hu : ∀ i, ‖point (.inr i)‖ ≤ r/2)
    (x : FullGrid (Fin n ⊕ T) N) (i : T) :
    embed (gridTorus label Q x i : F) =
      exp ((((markAddEquiv b x).1.val : V) / N) * point (.inr i)) *
      embed (gridRoot label (markAddEquiv b x) i : F) := by
  let t := ((x.1.val : V) / N) * point (.inr i)
  have ht : ‖t‖ ≤ r/2 := by
    unfold t
    rw [norm_mul, norm_div, norm_natCast_of_not_dvd hp hs hn, div_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans (hu i)
  have hi (u : V) : ‖φ u‖ = ‖u‖ := by simpa [dist_zero_right] using iso.dist_eq u 0
  have hpl : ‖(p : L)‖ = ‖(p : V)‖ := by simpa using hi p
  have he : φ (exp t) = exp (φ t) := by
    have h := (exp_hasSum_half hp hs hr hr1 hrad ht).1.map φ iso.continuous
    have h' := (exp_hasSum_half hp (hpl.trans_lt hs) hr hr1 (hrad.trans_eq hpl.symm)
      ((hi t).trans_le ht)).1
    exact HasSum.unique (by simpa only [Function.comp_def, map_div₀, map_pow, map_natCast] using h) h'
  apply iso.injective
  rw [markAddEquiv_apply, map_mul, compat, compat]
  have he' : φ (exp t) = exp (((x.1.val : L) / N) * w i) := by
    rw [he]
    simp only [t, map_mul, map_div₀, map_natCast, hpoint]
  rw [he', ← hexp]
  exact congrArg (fun u : vectorPoints E T L => (u.2.toMul i : L)) (hshift x.1.val x.2.1)

end
end Q484.QuantTheta
