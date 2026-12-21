import Mathlib
namespace Q484.Native1421
variable {R V I : Type*} [CommRing R] [AddCommGroup V] [Module R V] [LE I]
abbrev Upper18 (I : Type*) [LE I] := {ij : I × I // ij.1 ≤ ij.2}
abbrev State18 (R V I : Type*) [LE I] := R × (I → V) × (Upper18 I → R) × R

def act18 (B : V →ₗ[R] V →ₗ[R] R) (ε : R) (n : ℤ)
    (u : I → V) (c : Upper18 I → R) (p : State18 R V I) : State18 R V I :=
  (p.1, fun i => p.2.1 i + ((n : R) * p.1) • u i,
   fun ij => p.2.2.1 ij + ε * B (p.2.1 ij.val.1) (u ij.val.2) + p.1 * c ij, p.2.2.2)

theorem fourth18Composition (B : V →ₗ[R] V →ₗ[R] R) (ε : R) (n : ℤ)
    (u w : I → V) (c d : Upper18 I → R) (p : State18 R V I) :
    act18 B ε n w d (act18 B ε n u c p) =
      act18 B ε n (u+w) (fun ij => c ij + d ij +
        ε * (n : R) * B (u ij.val.1) (w ij.val.2)) p := by
  rcases p with ⟨x,v,Z,S⟩
  unfold act18
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext i
    simp only [Pi.add_apply, smul_add, add_assoc]
  · funext ij
    simp only [Pi.add_apply, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
    ring

theorem fourth18Correct (B : V →ₗ[R] V →ₗ[R] R) (ε : R) (n : ℤ)
    (u : I → V) (c target : Upper18 I → R) :
    act18 B ε n 0 (target-c) ∘ act18 B ε n u c = act18 B ε n u target := by
  funext p
  rw [Function.comp_apply, fourth18Composition]
  have hc : (fun ij => c ij + (target-c) ij +
      ε * (n : R) * B (u ij.val.1) ((0 : I → V) ij.val.2)) = target := by
    funext ij
    simp only [Pi.sub_apply, Pi.zero_apply, map_zero, mul_zero, add_zero]
    ring
  rw [hc, add_zero]
end Q484.Native1421
