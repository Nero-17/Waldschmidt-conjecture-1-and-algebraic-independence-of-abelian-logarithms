import Q484.HeightComplex.FrameDerivation
import Q484.HeightComplex.PrincipalDirection

namespace Q484.Height.MarkedProjection
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
variable {I : Type} {K : I → Type}

structure EllipticChart (K : I → Type) where
  X : ℂ → ℂ
  Y : ℂ → ℂ
  ζ : ℂ → ℂ
  S : ℂ → ℂ
  g₂ : ℂ
  q : ∀ i, K i → ℂ
  s : ∀ i, K i → ℂ
  hd : Differentiable ℂ S
  hs : ∀ i j, s i j ≠ 0
  hq : ∀ i j, S (q i j) ≠ 0
  hlog : ∀ u, S u ≠ 0 → deriv S u / S u = ζ u
  hX : ∀ u, S u ≠ 0 → HasDerivAt X (Y u) u
  hY : ∀ u, S u ≠ 0 → HasDerivAt Y (6 * X u ^ 2 - g₂ / 2) u
  hζ : ∀ u, S u ≠ 0 → HasDerivAt ζ (-X u) u
  hadd : ∀ u i j, S u ≠ 0 → S (u + q i j) ≠ 0 → X u - X (q i j) ≠ 0 →
    ζ (u + q i j) - ζ u = ζ (q i j) + (Y u - Y (q i j)) / (2 * (X u - X (q i j)))

def EllipticChart.values (E : EllipticChart K) (x : ℂ) (z t : I → ℂ)
    (γ : ∀ i, K i → ℂ) : Values (F := ℂ) K :=
  ⟨x,fun i => t i - E.ζ (z i),fun i => E.X (z i),fun i => E.Y (z i),
    fun i j => E.X (E.q i j),fun i j => Complex.exp (γ i j) *
      (E.s i j * E.S (z i + E.q i j) / (E.S (z i) * E.S (E.q i j)) *
        Complex.exp (-(t i * E.q i j)))⟩

def affine (v : Values (F := ℂ) K) (j : Unit × P K) : ℂ :=
  match j.2 with
  | none => 1
  | some k => coord v k

theorem affine_map {F : Type} [Field F] (τ : F →+* ℂ) {ok : Prop}
    (a : Values (F := F) K) (u : Values (F := ℂ) K)
    (ho : ∀ t, point ok a t (denom K t) ≠ 0)
    (hx : τ a.X = u.X) (hb : ∀ i, τ (a.B i) = u.B i)
    (hw : ∀ i, τ (a.W i) = u.W i) (hw' : ∀ i, τ (a.W' i) = u.W' i)
    (hu : ∀ i j, τ (a.U i j) = u.U i j) (hy : ∀ i j, τ (a.Y i j) = u.Y i j)
    (j : Unit × P K) : τ (ratio (point ok a) j) = affine u j := by
  have h := (valid ok a).mp ho
  rcases j with ⟨_,_|(_|⟨i,r⟩|⟨⟨i,j⟩,r⟩)⟩
  · simp [affine,ratio,point,denom,h]
  · simp [affine,ratio,point,denom,h,coord,hx]
  · fin_cases r <;> simp [affine,ratio,point,denom,h,coord,hb,hw,hw']
  · fin_cases r <;> simp [affine,ratio,point,denom,h,coord,hw,hu,hy]

theorem affine_deriv (E : EllipticChart K) (a : Frame K ℂ)
    (x : ℂ → ℂ) (z t : ℂ → I → ℂ) (γ : ℂ → ∀ i, K i → ℂ) (u : ℂ)
    (hx : HasDerivAt x a.scalar u)
    (hz : ∀ i, HasDerivAt (fun c => z c i) (a.z i) u)
    (ht : ∀ i, HasDerivAt (fun c => t c i) (a.t i) u)
    (hg : ∀ i j, HasDerivAt (fun c => γ c i j)
      (a.alpha i j - E.ζ (E.q i j) * a.z i + E.q i j * a.t i) u)
    (h₀ : ∀ i, E.S (z u i) ≠ 0)
    (h₁ : ∀ i j, E.S (z u i + E.q i j) ≠ 0)
    (hne : ∀ i j, E.X (z u i) - E.X (E.q i j) ≠ 0)
    (j : Unit × P K) :
    let v := fun c => affine (E.values (x c) (z c) (t c) (γ c))
    HasDerivAt (fun c => v c j)
      (frameValue E.g₂ (fun i k => E.Y (E.q i k)) a (v u) j) u := by
  intro v
  rcases j with ⟨_,_|(_|⟨i,r⟩|⟨⟨i,j⟩,r⟩)⟩
  · exact hasDerivAt_const u (1 : ℂ)
  · exact hx
  · obtain ⟨hX,hY,hb⟩ := principalXYZ (hz i) (ht i) (E.hX _ (h₀ i)) (E.hY _ (h₀ i))
      (E.hζ _ (h₀ i))
    fin_cases r
    · exact hb
    · exact hX
    · exact hY
  · have H := principalNode (hz i) (ht i) (hg i j) (E.hX _ (h₀ i)) (E.hY _ (h₀ i))
      (E.hζ _ (h₀ i)) (hne i j) E.hd (E.hs i j) (E.hq i j) (h₀ i) (h₁ i j)
      E.hlog (E.hadd _ i j (h₀ i) (h₁ i j) (hne i j))
    dsimp only at H
    rw [show a.alpha i j - E.ζ (E.q i j) * a.z i + E.q i j * a.t i +
      E.ζ (E.q i j) * a.z i - E.q i j * a.t i = a.alpha i j by ring] at H
    fin_cases r
    · exact H.2.2.2.1
    · exact H.2.2.2.2.1
    · exact H.2.2.2.2.2

#print axioms affine_map
#print axioms affine_deriv
end
end Q484.Height.MarkedProjection
