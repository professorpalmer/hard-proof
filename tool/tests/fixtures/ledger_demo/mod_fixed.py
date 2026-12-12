def clamp(x, lo, hi):
    """Return x limited to the range lo..hi, both ends included."""
    if x < lo:
        return lo
    if x > hi:
        return hi
    return x
