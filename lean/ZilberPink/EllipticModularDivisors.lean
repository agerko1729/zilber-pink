import ZilberPink.EllipticModularOptima

/-!
# Simultaneous CM divisors of half-plane systems

Independence of two factors somewhere on the subvariety suffices.
There is no upper bound on the total generic orbit dimension.
-/

namespace ZilberPink.Legendre.Factors

open Coordinates UpperCharts Set
noncomputable section

variable {I : Type} [Finite I] (u : I → ℂ)

theorem classes_ncard_le : (classes u).ncard ≤ Nat.card I :=
  (ncard_image_le (toFinite _)).trans (ncard_le_card _)

theorem classes_ncard_eq_zero : (classes u).ncard = 0 ↔ ∀ i, QuadraticSlope (u i) := by
  rw [Set.ncard_eq_zero (toFinite _)]
  constructor
  · intro h i
    by_contra hi
    exact Set.notMem_empty _ (h ▸ (show {j | Related (u i) (u j)} ∈ classes u from ⟨i,hi,rfl⟩))
  intro h
  exact eq_empty_iff_forall_notMem.mpr fun _ ⟨i,hi,_⟩ => hi (h i)

theorem exists_two_classes (h : 2 ≤ (classes u).ncard) :
    ∃ f : Fin 2 → I, 2 ≤ (classes (u ∘ f)).ncard := by
  by_contra! hn
  have he : (classes u).ncard ≤ 1 := by
    apply (ncard_le_one (toFinite _)).mpr
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    let v := u ∘ ![i,j]
    have hv : (classes v).ncard ≤ 1 := Nat.le_of_lt_succ (hn ![i,j])
    have hs := (ncard_le_one (toFinite _)).mp hv
    have h₀ : {k | Related (v 0) (v k)} ∈ classes v := ⟨0,hi,rfl⟩
    have h₁ : {k | Related (v 1) (v k)} ∈ classes v := ⟨1,hj,rfl⟩
    exact (same_class_iff u i j).mpr ((same_class_iff v 0 1).mp (hs _ h₀ _ h₁))
  omega

variable {S : ModelObj} {k r : ℕ} {V : Variation S.M r} (U : Fin k → UpperCharts S.M)

theorem finite_zero_divisors_of_modular_ranks
    (hr : ∀ x, V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    {Y : Subvariety S.X} (ha : 2 ≤ V.data.a Y) :
    {Z : Subvariety S.X | Z ≤ Y ∧ sdim Y ≤ sdim Z + 1 ∧ V.data.a Z = 0}.Finite := by
  let t := fun (x : S.X) i => (U i).value x x
  obtain ⟨x,hx,he⟩ := (V.domain_isGreatest Y).1
  have h₁ : 2 ≤ (classes (t x)).ncard := by rw [← he,hr] at ha; exact_mod_cast ha
  obtain ⟨f,hf⟩ := exists_two_classes (t x) h₁
  let W := (system (U ∘ f)).V
  have hW (x : S.X) : W.pointOrbitRank x = (classes (t x ∘ f)).ncard := system_rank _ x
  have hw : 2 ≤ W.data.a Y := by
    have h := (W.domain_isGreatest Y).2 ⟨x,hx,rfl⟩
    rw [hW] at h
    omega
  have hb : W.data.a (whole S.X) ≤ 2 := by
    obtain ⟨y,_,hy⟩ := (W.domain_isGreatest _).1
    rw [← hy,hW]
    exact_mod_cast (show (classes (t y ∘ f)).ncard ≤ 2 by simpa using classes_ncard_le (t y ∘ f))
  have ho : W.FiniteOptima := finiteOptima_upperCharts (U ∘ f) hb
  refine (ho _ Y.isClosed).subset ?_
  rintro Z ⟨hle,hd,hZ⟩
  have hz : W.data.a Z = 0 := by
    obtain ⟨y,hy,hh⟩ := (W.domain_isGreatest Z).1
    have hp := (V.domain_isGreatest Z).2 ⟨y,hy,rfl⟩
    rw [hr,hZ] at hp
    have he' : (classes (t y)).ncard = 0 := by change ((classes (t y)).ncard : ℤ) ≤ 0 at hp; omega
    have hq := (classes_ncard_eq_zero (t y)).mp he'
    rw [← hh,hW,(classes_ncard_eq_zero (t y ∘ f)).mpr (fun i => hq (f i))]
    rfl
  refine ⟨hle,fun T hT hlt => ?_⟩
  have ht : T = Y := by
    by_contra hn
    have hl := sdim_strictMono S.smooth.1 hlt
    have hu := sdim_strictMono S.smooth.1 (lt_of_le_of_ne (show T ≤ Y from hT) hn)
    omega
  subst T
  change W.data.a Z - sdim Z < W.data.a Y - sdim Y
  omega

end
end ZilberPink.Legendre.Factors
