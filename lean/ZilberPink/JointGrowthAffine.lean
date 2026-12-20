import ZilberPink.JointGrowthSlope

/-!
# The maximal joint orbit rank is eventually affine

The assertion holds for every nonempty set of points, with
no density or field-of-definition assumption.
-/

namespace ZilberPink.Coordinates.JointGrowth

open Set
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w) (S : Set B.X) (hs : S.Nonempty)

def values (n : ℕ) : Set ℤ :=
  {z | ∃ L : List B.X, L.length = n ∧ (∀ x ∈ L, x ∈ S) ∧ size W L = z}

def maximum (n : ℕ) : ℤ := sSup (values W S n)

include hs

theorem maximum_spec (n : ℕ) : IsGreatest (values W S n) (maximum W S n) := by
  have hn : (values W S n).Nonempty := by
    obtain ⟨x,hx⟩ := hs
    exact ⟨_,List.replicate n x,List.length_replicate,fun y hy => (List.eq_of_mem_replicate hy).symm ▸ hx,rfl⟩
  have hb : BddAbove (values W S n) := by
    obtain ⟨c,hc⟩ := size_le W S hs
    refine ⟨(n:ℤ)*slope W S+c,?_⟩
    rintro _ ⟨L,rfl,hL,rfl⟩
    exact hc L hL
  exact ⟨Int.csSup_mem hn hb,fun _ hh => le_csSup hb hh⟩

theorem maximum_gain (n : ℕ) : maximum W S n + slope W S ≤ maximum W S (n+1) := by
  obtain ⟨L,hl,hL,he⟩ := (maximum_spec W S hs n).1
  obtain ⟨x,hx,hg⟩ := width_attained W S hs L
  have hu := (maximum_spec W S hs (n+1)).2 (show size W (x::L) ∈ values W S (n+1) from
    ⟨_,by rw [List.length_cons,hl],List.forall_mem_cons.mpr ⟨hx,hL⟩,rfl⟩)
  have hk := slope_le_width W S hs L
  unfold gain at hg
  omega

theorem eventually_affine : ∃ (N : ℕ) (c : ℤ), ∀ n ≥ N, maximum W S n = (n:ℤ) * slope W S + c := by
  let u := fun n : ℕ => maximum W S n - (n:ℤ) * slope W S
  have hu : Monotone u := monotone_nat_of_le_succ fun n => by
    have hm := maximum_gain W S hs n
    simp only [u,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    omega
  have hb : BddAbove (range u) := by
    obtain ⟨c,hc⟩ := size_le W S hs
    refine ⟨c,?_⟩
    rintro _ ⟨n,rfl⟩
    obtain ⟨L,hl,hL,he⟩ := (maximum_spec W S hs n).1
    have ht := hc L hL
    rw [he,hl] at ht
    exact sub_le_iff_le_add'.mpr ht
  obtain ⟨N,hN⟩ := Int.csSup_mem (range_nonempty u) hb
  refine ⟨N,u N,fun n hn => ?_⟩
  have he := le_antisymm ((le_csSup hb (mem_range_self n)).trans_eq hN.symm) (hu hn)
  exact sub_eq_iff_eq_add'.mp he

/-- Although the infimum defining the slope ranges over lists from
the whole base, a list entirely inside the specified subset attains it. -/
theorem attained_inside : ∃ L : List B.X, (∀ x ∈ L, x ∈ S) ∧ width W S L = slope W S := by
  obtain ⟨N,c,hc⟩ := eventually_affine W S hs
  obtain ⟨L,hl,hL,he⟩ := (maximum_spec W S hs N).1
  obtain ⟨x,hx,hg⟩ := width_attained W S hs L
  have hu := (maximum_spec W S hs (N+1)).2 (show size W (x::L) ∈ values W S (N+1) from
    ⟨_,by rw [List.length_cons,hl],List.forall_mem_cons.mpr ⟨hx,hL⟩,rfl⟩)
  rw [hc N le_rfl] at he
  rw [hc (N+1) (Nat.le_succ _),Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hu
  unfold gain at hg
  exact ⟨L,hL,le_antisymm (by omega) (slope_le_width W S hs L)⟩

end
end ZilberPink.Coordinates.JointGrowth
