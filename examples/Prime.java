class Prime {
  static boolean isPrime(int n) {
    if (n < 2) return false;
    int d = 2;
    while (d * d <= n) {
      if (n % d == 0) return false;
      d = d + 1;
    }
    return true;
  }
  public static void main(String[] args) {
    for (int i = 2; i < 50; i = i + 1) {
      if (isPrime(i)) {
        System.out.println(i);
      }
    }
  }
}
