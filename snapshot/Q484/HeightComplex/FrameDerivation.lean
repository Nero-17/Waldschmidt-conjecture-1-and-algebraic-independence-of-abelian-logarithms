import Q484.HeightFull.MarkedProjection

namespace Q484.Height.MarkedProjection
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1200000
variable {I L : Type} {K : I → Type} [Field L]

structure Frame (K : I → Type) (L : Type) where
  scalar : L
  z : I → L
  t : I → L
  alpha : ∀ i, K i → L

def yFactor (a : Frame K L) (Y : ∀ i, K i → L) (i : I) (j : K i) :
    MvPolynomial (Unit × P K) L :=
  C (a.alpha i j) + (X (w' K i) - C (Y i j)) * C ((2 : L)⁻¹) * X (inv K i j) * C (a.z i)

/-- In the invariant form basis dx, dz, dt, alpha. The first homogeneous
coordinate normalizes to one, so its derivative is zero. -/
def frameW (g₂ : L) (Y : ∀ i, K i → L) (a : Frame K L) :
    Unit × P K → MvPolynomial (Unit × P K) L
  | (_,none) => 0
  | (_,some (.inl _)) => C a.scalar
  | (_,some (.inr (.inl (i,r)))) =>
      ![C (a.t i) + X (w K i) * C (a.z i),
        X (w' K i) * C (a.z i),
        (C 6 * X (w K i)^2 - C (g₂ / 2)) * C (a.z i)] r
  | (_,some (.inr (.inr (⟨i,j⟩,r)))) =>
      ![-X (w' K i) * C (a.z i) * X (inv K i j)^2,
        X (y K i j) * yFactor a Y i j,
        -X (yinv K i j) * yFactor a Y i j] r

def frameValue (g₂ : L) (Y : ∀ i, K i → L) (a : Frame K L) (v : Unit × P K → L) :
    Unit × P K → L
  | (_,none) => 0
  | (_,some (.inl _)) => a.scalar
  | (_,some (.inr (.inl (i,r)))) =>
      ![a.t i + v (w K i) * a.z i,
        v (w' K i) * a.z i,
        (6 * v (w K i)^2 - g₂ / 2) * a.z i] r
  | (_,some (.inr (.inr (⟨i,j⟩,r)))) =>
      let D := a.alpha i j + (v (w' K i) - Y i j) / 2 * v (inv K i j) * a.z i
      ![-v (w' K i) * a.z i * v (inv K i j)^2,
        v (y K i j) * D, -v (yinv K i j) * D] r

def Frame.map {F : Type} [Field F] (a : Frame K L) (τ : L →+* F) : Frame K F :=
  ⟨τ a.scalar,fun i => τ (a.z i),fun i => τ (a.t i), fun i j => τ (a.alpha i j)⟩

theorem frameW_eval {F : Type} [Field F] (τ : L →+* F) (g₂ : L) (Y : ∀ i, K i → L)
    (a : Frame K L) (v : Unit × P K → F) (j : Unit × P K) :
    eval v (MvPolynomial.map τ (frameW g₂ Y a j)) =
      frameValue (τ g₂) (fun i j => τ (Y i j)) (a.map τ) v j := by
  rcases j with ⟨_,_|(_|⟨i,r⟩|⟨⟨i,j⟩,r⟩)⟩
  · simp [frameW,frameValue]
  · simp [frameW,frameValue,Frame.map]
  · fin_cases r <;> simp [frameW,frameValue,Frame.map,map_ofNat]
  · fin_cases r <;> simp [frameW,frameValue,Frame.map,yFactor,div_eq_mul_inv,map_ofNat]

#print axioms frameW_eval
end
end Q484.Height.MarkedProjection
