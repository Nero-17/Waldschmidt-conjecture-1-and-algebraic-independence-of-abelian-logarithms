import Q484.HeightComplex.FrameManyGrid

namespace Q484.Height.MarkedProjection
open Q484.FourierCut MvPolynomial Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {I L F : Type} {K : I → Type} [Field L] [Field F] [Algebra L F]
    {d k : ℕ} {G : Type}

structure GridManyValues (τ : F →+* ℂ) (v : Values (F := F) K) (A : FrameForms K d)
    (E : I → EllipticChart K) (p : Fin d → ℂ) : Prop where
  scalar : τ v.X = (A.manyValues E p).X
  second : ∀ i, τ (v.B i) = (A.manyValues E p).B i
  wp : ∀ i, τ (v.W i) = (A.manyValues E p).W i
  wp' : ∀ i, τ (v.W' i) = (A.manyValues E p).W' i
  mark : ∀ i j, τ (v.U i j) = (A.manyValues E p).U i j
  torus : ∀ i j, τ (v.Y i j) = (A.manyValues E p).Y i j
  regular : ∀ i, (E i).S (A.z i p) ≠ 0
  plus : ∀ i j, (E i).S (A.z i p + (E i).q i j) ≠ 0
  separated : ∀ i j, (E i).X (A.z i p) - (E i).X ((E i).q i j) ≠ 0

theorem pointManyGrid [Finite I] [∀ i, Finite (K i)]
    (τ : F →+* ℂ) (g₂ : I → L) (Y : ∀ i, K i → L) (a : Fin d → Frame K L)
    (A : FrameForms K d) (E : I → EllipticChart K) (M : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (ok : G → Prop) (v : G → Values (F := F) K)
    (grid : G → Fin d → ℝ) (Ω : Set (Fin d → ℝ)) (η : ℝ)
    (h₂ : ∀ i, τ (algebraMap L F (g₂ i)) = (E i).g₂)
    (hY : ∀ i j, τ (algebraMap L F (Y i j)) = (E i).Y ((E i).q i j))
    (hx : ∀ r l, A.x (symbolDirections (M r) l) = τ (algebraMap L F (a l).scalar))
    (hz : ∀ r i l, A.z i (symbolDirections (M r) l) = τ (algebraMap L F ((a l).z i)))
    (ht : ∀ r i l, A.t i (symbolDirections (M r) l) = τ (algebraMap L F ((a l).t i)))
    (hg : ∀ r i j l, A.γ i j (symbolDirections (M r) l) =
      τ (algebraMap L F ((a l).alpha i j)) - (E i).ζ ((E i).q i j) * τ (algebraMap L F ((a l).z i)) +
        (E i).q i j * τ (algebraMap L F ((a l).t i)))
    (hv : ∀ x, ok x → GridManyValues τ (v x) A E
      (fun j => (grid x j : ℂ))) :
    let u := fun x => point (ok x) (v x)
    ∀ x, (∀ t, u x t (denom K t) ≠ 0) →
      3 * η ≤ Metric.infDist (grid x) Ωᶜ →
      let p := fun j => (grid x j : ℂ)
      (∀ j : Unit × P K, τ (u x j.1 j.2 / u x j.1 (denom K j.1)) = A.manyChart E p j) ∧
      ∀ r (z : Fin d → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
        HasDerivAt (fun c : ℂ => A.manyChart E (p + ∑ i, (c • z) i • symbolDirections (M r) i) j)
          (∑ i, z i * eval (A.manyChart E (p + ∑ l, (t • z) l • symbolDirections (M r) l))
            (MvPolynomial.map (τ.comp (algebraMap L F)) (frameManyW g₂ Y (a i) j))) t := by
  intro u x hu _ p
  have H := hv x ((valid (ok x) (v x)).mp hu)
  exact ⟨affine_map τ (v x) (A.manyValues E p) hu H.scalar H.second H.wp H.wp' H.mark H.torus,
    fun r => frameManyGrid (τ.comp (algebraMap L F)) g₂ Y a A E (M r) h₂ hY
      (hx r) (hz r) (ht r) (hg r) p H.regular H.plus H.separated⟩

#print axioms pointManyGrid
end
end Q484.Height.MarkedProjection
