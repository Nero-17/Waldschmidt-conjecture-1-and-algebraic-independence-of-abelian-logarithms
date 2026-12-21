import Q484.HeightFull.GridPhysicalValues
import Q484.HeightFull.MarkedDeletion

namespace Q484.Height.MarkedProjection
open WeierstrassCurve.Affine SigmaPeriods
noncomputable section
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    (W : WeierstrassCurve.Affine K) {I : Type} {J : I → Type}
local notation "Pt" => Point (W.baseChange L)

theorem gridPhysical_transport (g : L ≃ₐ[K] L) (m N : ℕ)
    (Q Q' : I → Pt) (P : ∀ i, J i → Pt) (B B' : I → L) (c c' : ∀ i, J i → L)
    (hq : ∀ i, Q' i = Point.map (W' := W) g.toAlgHom (Q i))
    (hp : ∀ i j, Point.map (W' := W) g.toAlgHom (P i j) = P i j)
    (hb : ∀ i, g (B i) = B' i) (hc : ∀ i j, g (c i j) = c' i j) :
    transport g (gridPhysical W m N Q P B c) = gridPhysical W m N Q' P B' c' := by
  have hx (p : Pt) : g (gridAffineX W p) =
      gridAffineX W (Point.map (W' := W) g.toAlgHom p) := by
    cases p with
    | zero => exact map_zero g
    | some x y h => rfl
  have hy (p : Pt) : g (gridAffineY W p) =
      gridAffineY W (Point.map (W' := W) g.toAlgHom p) := by
    cases p with
    | zero => exact map_zero g
    | some x y h =>
      change g (2*y) = 2*g y
      rw [map_mul, map_ofNat]
  simp only [transport, gridPhysical, gridParameter, map_div₀, map_natCast, map_mul,
    map_neg, map_ofNat, hb, hc, hx, hy, hp, hq]

variable {A Z E : Type} [AddCommGroup E] [MulAction (L ≃ₐ[K] L) Z]
  [DistribMulAction (L ≃ₐ[K] L) E]
local notation "Idx" => I ⊕ (Bool × Fin 2)

def gridPhysicalFamily (Q : Z → I → E) (D : ∀ i, J i → E) (e : E → Pt)
    (m : A → ℕ) (N : ℕ)
    (B : A → Z → (Bool → Fin 2 → E) → Idx → L)
    (c : A → Z → (Bool → Fin 2 → E) → ∀ i, Labels J i → L)
    (r : A) (z : Z) (Y : Bool → Fin 2 → E) : Values (F := L) (Labels J) :=
  gridPhysical W (m r) N (fun i => e (combined (Q z) Y i))
    (fun i j => e (marks D i j)) (B r z Y) (c r z Y)

theorem gridPhysical_projection_galois (Q : Z → I → E) (D : ∀ i, J i → E) (e : E → Pt)
    (m : A → ℕ) (N : ℕ)
    (B : A → Z → (Bool → Fin 2 → E) → Idx → L)
    (c : A → Z → (Bool → Fin 2 → E) → ∀ i, Labels J i → L)
    (hq : ∀ (g : L ≃ₐ[K] L) z i, g • Q z i = Q (g • z) i)
    (hd : ∀ (g : L ≃ₐ[K] L) i j, g • D i j = D i j)
    (he : ∀ (g : L ≃ₐ[K] L) y, e (g • y) = Point.map (W' := W) g.toAlgHom (e y))
    (hb : ∀ (g : L ≃ₐ[K] L) r z Y, Good (Q z) D → (∀ s i, Y s i ≠ 0) →
      ∀ i, g (B r z Y i) = B r (g • z) (fun s i => g • Y s i) i)
    (hc : ∀ (g : L ≃ₐ[K] L) r z Y, Good (Q z) D → (∀ s i, Y s i ≠ 0) →
      ∀ i j, g (c r z Y i j) = c r (g • z) (fun s i => g • Y s i) i j)
    (g : L ≃ₐ[K] L) (r : A) (z : Z) (Y : Bool → Fin 2 → E) (t : Unit) :
    let proj := projection Q D (gridPhysicalFamily W Q D e m N B c)
    ∃ v : Lˣ, ∀ j, g (proj r z Y t j) =
      (v : L) * proj r (g • z) (fun s i => g • Y s i) t j := by
  refine projection_galois Q D (gridPhysicalFamily W Q D e m N B c) hq hd ?_ g r z Y t
  intro σ a x y h h'
  unfold gridPhysicalFamily
  refine gridPhysical_transport W σ _ _ _ _ _ _ _ _ _ ?_ ?_ (hb σ a x y h h') (hc σ a x y h h')
  · intro i
    rw [← he]
    cases i with
    | inl i => exact congrArg e (hq σ x i).symm
    | inr i => rfl
  · intro i j
    rw [← he]
    cases i with
    | inl i => exact congrArg e (hd σ i j)
    | inr i => exact Empty.elim j

#print axioms gridPhysical_transport
#print axioms gridPhysical_projection_galois
end
end Q484.Height.MarkedProjection
