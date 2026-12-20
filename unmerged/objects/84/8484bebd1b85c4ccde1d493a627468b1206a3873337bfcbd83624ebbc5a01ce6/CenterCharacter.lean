import Q484.General.MarkAutomorphism
import Q484.Mixed.ReceivingLayer
import Q484.Mixed.ReceivingVectorRows

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.Geometry Q484.Readout Q484.General NormedSpace

variable {K F L I T : Type} [Field K] [Field F] [Algebra K F]
    [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {N : ℕ} [NeZero N]

theorem labelCharacterRoot
    (label : (I → ZMod N) →+ vectorPoints E T F)
    (x : I → ZMod N) (i : T) : ((label x).2.toMul i : F)^N = 1 := by
  have ht : (label x).2.toMul ^ N = 1 :=
    congrArg (fun y : vectorPoints E T F => y.2.toMul) (kummer_label_torsion label x)
  rw [← Units.val_pow_eq_pow_val]
  exact congrArg (fun u : Fˣ => (u : F)) (congrFun ht i)

theorem centerCharacter (σ : F →ₐ[K] L)
    (label : (I → ZMod N) →+ vectorPoints E T F)
    (Q : vectorPoints E T F) (z : vectorPoints E T L)
    (b : I → ZMod N) (w : T → L)
    (hrow : ∀ (j : ℕ) x, receivingVector E T σ (j • Q + label x) =
      j • z + receivingVector E T σ (label (x + j • b)))
    (hz : ∀ (j : Fin N) i, ((j.val • z).2.toMul i : L) = exp (((j.val : L) / N) * w i))
    (y : FullGrid I N) (i : T) :
    σ.toRingHom (((y.1.val • Q + label y.2.1).2.toMul i) : F) =
      exp ((((markAddEquiv b y).1.val : L) / N) * w i) *
        σ.toRingHom ((label (markAddEquiv b y).2.1).2.toMul i : F) := by
  rw [markAddEquiv_apply]
  dsimp only
  rw [← hz]
  exact congrArg (fun a : vectorPoints E T L => (a.2.toMul i : L)) (hrow y.1.val y.2.1)

theorem auxiliaryCharacter (label : (I → ZMod N) →+ vectorPoints E T F)
    (b : I → ZMod N) (y : FullGrid I N) (j : I) :
    (label ((markAddEquiv b y).2.2 j)).2.toMul = (label (y.2.2 j)).2.toMul := by
  rw [markAddEquiv_apply]

end Q484.Mixed
