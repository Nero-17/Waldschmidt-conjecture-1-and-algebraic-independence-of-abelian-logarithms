import Q484.CrystalFull.TransportTorsorChange21
import Q484.CrystalFull.TransportModelGridPrimitive20

namespace Q484.CrystalFull
open Q484.Crystal
universe u
set_option maxHeartbeats 2700000

theorem torsorAtlasU22 {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (W : WeierstrassCurve.Affine R) [W.IsElliptic] {K : Ideal S}
    (d : DividedPowers K) {N : ℕ} (pos : 0 < N) (hs : (N : S) = 0)
    (i j k l : pdAffineIntersection W →ₐ[R] S)
    (hij : ∀ x, i x - j x ∈ K) (hjk : ∀ x, j x - k x ∈ K)
    (hkl : ∀ x, k x - l x ∈ K) :
    ∃ P : TracePathAtlas R S (pdAffineIntersection W) K N (ULift.{u} (Fin 4)),
      P.f ⟨0⟩ = i ∧ P.f ⟨1⟩ = j ∧ P.f ⟨2⟩ = k ∧ P.f ⟨3⟩ = l := by
  let F : Fin 4 → pdAffineIntersection W →ₐ[R] S := ![i,j,k,l]
  have same (a : Fin 4) (x : pdAffineIntersection W) :
      Ideal.Quotient.mk K (F a x) = Ideal.Quotient.mk K (l x) := by
    have h₀ := Ideal.Quotient.eq.mpr (hij x)
    have h₁ := Ideal.Quotient.eq.mpr (hjk x)
    have h₂ := Ideal.Quotient.eq.mpr (hkl x)
    fin_cases a
    · exact h₀.trans (h₁.trans h₂)
    · exact h₁.trans h₂
    · exact h₂
    · rfl
  obtain ⟨P,hP⟩ := trace_path_local_atlas W (pdAffineIntersection W) d pos hs (fun a : ULift.{u} (Fin 4) => F a.down)
    (fun a b x => Ideal.Quotient.eq.mp ((same a.down x).trans (same b.down x).symm))
  refine ⟨P,?_⟩
  rw [hP]
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms torsorAtlasU22
end Q484.CrystalFull

