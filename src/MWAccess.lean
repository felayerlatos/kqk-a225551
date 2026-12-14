import MWGrants
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local
namespace KQKLab.Tile
set_option maxHeartbeats 900000

theorem bit_if {c : Bool} {Y : Pt} (hc : c = true) :
    lit (if c then mark Y else 0) Y := by rw [if_pos hc];exact hit_mark Y

theorem center {Y : Pt} (h : Box 1 Y) : lit (enlarge (mark O)) Y := by
  have b : Box 6 Y := by unfold Box at h ⊢;omega
  apply hit_total.mpr
  refine ⟨Y,?_,(hit_push b h).mpr ?_⟩
  · by_cases y : Y=O
    · exact List.mem_cons.mpr (.inl y)
    have step : KAdj O Y := by simp [Box,KAdj,abs_le,Prod.ext_iff] at y h ⊢;omega
    exact List.mem_cons.mpr (.inr (dir_mem step))
  · have eq : sub Y Y=O := by simp [sub,O]
    rw [eq];exact hit_mark O

theorem get_port {u p Y : Pt} (no : ¬DefenseLine p O) (t : Port u p Y) : lit (ports u p) Y := by
  simp only [ports,off no,Bool.false_eq_true,if_false,hit_or]
  rcases t with h|⟨a,h⟩|⟨a,h⟩|⟨a,h⟩|⟨a,h⟩|⟨a,h⟩|⟨a,h⟩|⟨a,h⟩|⟨a,h⟩
  · left;left;left;left;left;left;left;left;exact center h
  · subst Y
    left;left;left;left;left;left;left;right
    apply bit_if
    simpa only [bne_iff_ne,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,beq_iff_eq] using h
  · subst Y
    left;left;left;left;left;left;right
    apply bit_if
    simpa only [bne_iff_ne,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,beq_iff_eq] using h
  · subst Y
    left;left;left;left;left;right
    apply bit_if
    simpa only [Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,beq_iff_eq] using h
  · subst Y
    left;left;left;left;right
    apply bit_if
    exact bne_iff_ne.mpr h
  · subst Y
    left;left;left;right
    apply bit_if
    simpa only [Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,beq_iff_eq] using h
  · subst Y
    left;left;right
    apply bit_if
    exact bne_iff_ne.mpr h
  · subst Y
    left;right
    apply bit_if
    simpa only [Bool.and_eq_true, Bool.not_eq_true',bne_iff_ne,beq_iff_eq,← Bool.not_eq_true,small_ok,Bool.or_eq_true] using h
  · subst Y
    right
    apply bit_if
    simpa only [Bool.and_eq_true, Bool.not_eq_true',bne_iff_ne,beq_iff_eq,← Bool.not_eq_true,small_ok,Bool.or_eq_true] using h

theorem port_shift {u p U P Y : Pt} (hu : Match4 u U) (hp : LikeQ p P) (t : Port u p Y) :
    Port U P Y := by
  obtain ⟨hq,_,cx,cy⟩ := hp
  have localEq {a b X : Pt} (e : Match4 a b) (h : Box 4 X) : (a=X ↔ b=X) := by
    rcases e with rfl|⟨l,r⟩
    · exact Iff.rfl
    exact ⟨fun x => (l (x.symm ▸ h)).elim,fun x => (r (x.symm ▸ h)).elim⟩
  have edge : (¬Box 4 u ∨ sm u= -2) ↔ (¬Box 4 U ∨ sm U= -2) := by
    rcases hu with rfl|⟨l,r⟩
    · exact Iff.rfl
    · exact ⟨fun _ => .inl r,fun _ => .inl l⟩
  unfold Port at t ⊢
  unfold Ne at t
  rw [localEq (X:=(0,2)) hu (by simp [Box]),
      localEq (X:=(0,-2)) hu (by simp [Box]),
      localEq (X:=(-1,2)) hq (by simp [Box]),
      localEq (X:=(2,0)) hu (by simp [Box]),
      localEq (X:=(-2,0)) hu (by simp [Box]),
      localEq (X:=(2,-1)) hq (by simp [Box]),edge] at t
  simpa only [Ne,cx,cy] using t

theorem enter4 {m : Table} (done : Closed m)
    (Y u p : Pt) (far : Far u O) (np : p≠O) (ne : u≠p) (free : ¬DefenseLine p O)
    (t : Port u p Y) : Grant m 0 Y u p := by
  have smallY : Box 5 Y := by simp [Port,Box,Prod.ext_iff] at t ⊢;omega
  refine grant_row done far np ne smallY ?_
  intro U P hu hp
  exact .inl ⟨rfl,hit_or.mpr (.inl (get_port (match_off hp free) (port_shift hu hp t)))⟩

theorem seed_hit {X w q u p U P : Pt} (hu : Match4 u U) (hp : LikeQ p P)
    (seed : Seed X w q) (walk : Act w q u p) :
    lit (seedMoves U P) (plus X (sub u w)) := by
  obtain ⟨remote,state⟩ := seed
  obtain ⟨_,free,_,_,_,_,⟨a,rfl⟩|⟨rfl,_⟩⟩ := walk
  · have big : ¬Box 3 P := by
      rcases hp.1 with e|r
      · exact e ▸ remote
      have := r.2;unfold Box at this ⊢;omega
    have n := off (match_off hp free)
    have b : Box 4 u := by
      rcases state with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [KAdj,Box,abs_le] at a ⊢ <;> omega
    have eq := near_same hu b
    subst U
    rcases state with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have e : plus (1,0) (sub u (-3,0))=plus u (4,0) := by simp [Prod.ext_iff];omega
      rw [e];unfold seedMoves
      exact hit_or.mpr (.inl (hit_or.mpr (.inr (bit_if (by simp [n,away big,a])))))
    · have e : plus (0,1) (sub u (0,-3))=plus u (0,4) := by simp [Prod.ext_iff];omega
      rw [e];unfold seedMoves
      exact hit_or.mpr (.inr (bit_if (by simp [n,away big,a])))
  · have b : Box 4 u := by rcases state with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [Box]
    have eq := near_same hu b
    subst U
    have same : plus X (sub u u) = X := by simp [plus]
    rw [same];unfold seedMoves
    rcases state with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · apply hit_or.mpr;left;apply hit_or.mpr;left;apply hit_or.mpr;left
      rw [if_pos rfl];exact hit_mark _
    · apply hit_or.mpr;left;apply hit_or.mpr;left;apply hit_or.mpr;right
      rw [if_pos rfl];exact hit_mark _

theorem step_size {X w q u p : Pt} (hx : Box 4 X) (act : Act w q u p) :
    Box 5 (plus X (sub u w)) := by
  rcases act.2.2.2.2.2.2 with ⟨a,_⟩|⟨a,_⟩ <;>
    simp [Box,KAdj,abs_le,Prod.ext_iff] at a hx ⊢ <;> omega

theorem step_seed {m : Table} (done : Closed m)
    (X w q u p : Pt) (seed : Seed X w q) (act : Act w q u p) :
    Grant m 0 (plus X (sub u w)) u p := by
  have hx : Box 4 X := by rcases seed.2 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [Box]
  have b := act.2.2.2
  refine grant_row done b.1 b.2.1 b.2.2.1 (step_size hx act) ?_
  intro U P hu hp
  exact .inl ⟨rfl,hit_or.mpr (.inr (seed_hit hu hp seed act))⟩

#print axioms enter4
#print axioms step_seed
end KQKLab.Tile
