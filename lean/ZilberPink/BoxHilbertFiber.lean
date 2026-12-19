import ZilberPink.BoxHilbertValue
import ZilberPink.PacketCurveTest

/-!
# One transitive fiber of bounded cardinality

Finitely many integer linear combinations suffice. Only after the
specialization is one chosen to distinguish all possible tuples.
-/

namespace ZilberPink.BoxHilbert

open Polynomial
open CycloSpecialization (CoeffField)
noncomputable section

open Coordinates Precision.LineApprox.LocalPacket.Cluster.Curve

variable {q : ℕ}

theorem separator (S : Finset (Vec q)) :
    ∃ b ≤ S.card*S.card*q, Set.InjOn (fun x : Vec q => test x b) S := by
  classical
  let P := (S ×ˢ S).image (fun p => p.1 - p.2)
  obtain ⟨b,hb,he⟩ := exists_test P 0
  have hd : P.card ≤ S.card * S.card := Finset.card_image_le.trans_eq (Finset.card_product _ _)
  refine ⟨b,hb.trans (Nat.mul_le_mul_right _ hd),fun x hx y hy h => sub_eq_zero.mp (he (x-y) ?_ ?_)⟩
  · exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩
  change test x b = test y b at h
  simp only [test,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,Pi.zero_apply,zero_mul,Finset.sum_const_zero]
  exact sub_eq_zero.mpr h

variable {A R : Type} [CommRing A] [CommRing R] (ρ : A →+* R) (D : ℕ) (x : Fin q → R)
variable {F : CoeffField} (φ : A →+* F)

structure GoodFiber : Prop where
  count : ∃ s : Finset (Vec q), s.card ≤ D ∧ ∀ u, Above ρ φ u → u ∘ x ∈ s
  integral : ∀ u, Above ρ φ u → ∀ j, IsIntegral ℚ (u (x j))
  orbit : ∀ u v, Above ρ φ u → Above ρ φ v →
    ∃ σ : ℂ ≃+* ℂ, (∀ a : F, σ (a:ℂ) = a) ∧ σ ∘ (u ∘ x) = v ∘ x

def probe (b : ℕ) := ∑ i, x i * (b:R)^i.val

theorem map_probe (u : R →+* ℂ) (b : ℕ) : u (probe x b) = test (u ∘ x) b := by
  simp [probe,test]

theorem goodFiber_of_control (h : ∀ i, Controlled ρ D (x i) φ)
    (he : ∀ b ≤ D^q * D^q * q, Controlled ρ D (probe x b) φ) : GoodFiber ρ D x φ := by
  classical
  choose s hs hs' using fun i => (h i).count
  let S := Fintype.piFinset s
  have hS : S.card ≤ D^q := by
    rw [show S = Fintype.piFinset s from rfl,Fintype.card_piFinset]
    simpa using Finset.prod_le_prod' (s:=Finset.univ) (f:=fun i => (s i).card) (g:=fun _ => D) (fun i _ => hs i)
  have hv (u) (hu : Above ρ φ u) : u ∘ x ∈ S := Fintype.mem_piFinset.mpr fun j => hs' j u hu
  obtain ⟨b,hb,hi⟩ := separator S
  have hc := he b (hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hS hS)))
  obtain ⟨w,hw,hw'⟩ := hc.count
  let U := S.filter (fun v => test v b ∈ w)
  have hd : U.card ≤ w.card := by
    rw [← Finset.card_image_of_injOn (s:=U) (hi.mono (Finset.filter_subset _ _))]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr (fun _ h => (Finset.mem_filter.mp h).2))
  refine ⟨⟨U,hd.trans hw,fun u hu => Finset.mem_filter.mpr ⟨hv u hu,by rw [← map_probe]; exact hw' u hu⟩⟩,
    fun u hu j => (h j).integral u hu,fun u v hu hv' => ?_⟩
  obtain ⟨σ,hσ,hs⟩ := hc.orbit u v hu hv'
  refine ⟨σ,hσ,hi (hv _ (Above.aut ρ φ hu σ hσ)) (hv v hv') ?_⟩
  change test ((σ.toRingHom.comp u) ∘ x) b = test (v ∘ x) b
  rw [← map_probe,← map_probe]
  exact hs


theorem fiber_tests (H : ∀ z, Nonempty (Equation ρ D z)) :
    ∃ t : Tests A, ∀ (F : CoeffField) [NumberField F] (φ : A →+* F),
      Solves t φ → GoodFiber ρ D x φ := by
  classical
  let s := Finset.univ.image x ∪ (Finset.range (D^q * D^q * q + 1)).image (probe x)
  obtain ⟨t,ht⟩ := control_tests ρ D H s
  refine ⟨t,fun F _ φ h => goodFiber_of_control ρ D x φ (fun j => ht F φ h _ ?_) (fun b hb => ht F φ h _ ?_)⟩
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b,Finset.mem_range.mpr (Nat.lt_succ_of_le hb),rfl⟩)

end
end ZilberPink.BoxHilbert
