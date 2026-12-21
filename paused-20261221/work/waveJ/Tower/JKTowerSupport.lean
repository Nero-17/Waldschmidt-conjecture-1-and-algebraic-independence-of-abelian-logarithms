import JTowerSupport

namespace Q484.CompareFull.Split
open scoped Classical

theorem singleTowerMaskedSupport {B G W Ξ F : Type} [Fintype B] [Fintype G]
    [Field F] (K : W → Type) [∀ v, Field (K v)]
    (σ : ∀ v, F →+* K v) (except : W → Finset G)
    (A : Ξ → Matrix (B × G) (B × G) F)
    (D : ∀ v, Ξ → Matrix (B × G) (B × G) (K v)) :
    let Dstar := fun v z => Matrix.of fun (i j : B × G) =>
      if i.2 ∈ except v then D v z i j else (A z).map (σ v) i j
    ∀ v z, Function.support (fun i => ((A z).map (σ v) - Dstar v z) i) ⊆
      ↑((Finset.univ : Finset B) ×ˢ except v) := by
  intro Dstar v z
  apply singleTowerExceptionalRowSupport except v (σ v) (A z) (Dstar v z)
  intro i j hi
  simp [Dstar, hi]

#print axioms singleTowerMaskedSupport
end Q484.CompareFull.Split
